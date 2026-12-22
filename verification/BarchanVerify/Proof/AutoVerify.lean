import BarchanVerify.Evm
import BarchanVerify.Spec
import BarchanVerify.Spec.Stateful
import BarchanVerify.AutoMir
import BarchanVerify.Proof.DecodeTree
import BarchanVerify.Proof.Bytes
import BarchanVerify.Proof.Correct
import BarchanVerify.Proof.Stateful
import BarchanVerify.Proof.Create

/-!
# Reflective interval-based symbolic EVM verifier

Verifies compiled EVM runtimes against `AutoMir.ofPureMir` and `AutoMir.ofStoredMir` via a single
computable symbolic executor (`symExec`) that reduces in Lean's kernel (`decide +kernel`).

Key properties:
- Every instruction lookup and `JUMPDEST` check is backed directly by `buildTrees_lookup_decode`
  and `buildTrees_mem_dests` (one-pass `O(N)` scanning and balanced tree construction), so no
  per-contract layout lemma or redundant second decode pass is required.
- Tracks exact path conditions (`CALLVALUE`, 4-byte selector, `CALLDATASIZE`, and an integer
  interval `[varLo, varHi]` on the ABI argument or storage slot 0) and exact non-overflowing
  affine expressions `scale * (v - sub) + add`.
- At `REVERT (0, 0)`, checks that the path condition implies the independent MIR specification
  reverts for every concrete input satisfying the path condition; rejecting even a single valid
  boundary input causes verification to return `false`.
- Proves exact return or revert data, storage effects, untouched slots, and empty logs `[]` for
  every valid call, plus multi-call sequence preservation for `stored-counter`.
-/

namespace BarchanVerify.Proof.AutoVerify

open BarchanVerify Evm Spec AutoMir DecodeTree

/-! ## One-pass `O(N)` bytecode scanning and balanced tree construction -/

private def scanCode : List UInt8 → Nat → Nat → List (Nat × Instr) → List Nat →
    List (Nat × Instr) × List Nat
  | [], _, _, es, ds => (es, ds)
  | _ :: rest, pc, skip + 1, es, ds => scanCode rest (pc + 1) skip es ds
  | op :: rest, pc, 0, es, ds =>
    let ins := decode0 (op :: rest)
    let ds' := if op == 0x5b then pc :: ds else ds
    scanCode rest (pc + 1) (immediates0 op) ((pc, ins) :: es) ds'

private def buildInstrTreeAux : Nat → Nat → List (Nat × Instr) → InstrTree × List (Nat × Instr)
  | 0, _, xs => (.leaf, xs)
  | _, 0, xs => (.leaf, xs)
  | fuel + 1, n + 1, xs =>
    let rightN := n / 2
    let leftN := n - rightN
    let (r, rest1) := buildInstrTreeAux fuel rightN xs
    match rest1 with
    | [] => (r, [])
    | (pc, ins) :: rest2 =>
      let (l, rest3) := buildInstrTreeAux fuel leftN rest2
      (.node pc ins l r, rest3)

private def buildInstrTree (xs : List (Nat × Instr)) : InstrTree :=
  let n := xs.length
  (buildInstrTreeAux n n xs).1

private def buildDestTreeAux : Nat → Nat → List Nat → DestTree × List Nat
  | 0, _, xs => (.leaf, xs)
  | _, 0, xs => (.leaf, xs)
  | fuel + 1, n + 1, xs =>
    let rightN := n / 2
    let leftN := n - rightN
    let (r, rest1) := buildDestTreeAux fuel rightN xs
    match rest1 with
    | [] => (r, [])
    | pc :: rest2 =>
      let (l, rest3) := buildDestTreeAux fuel leftN rest2
      (.node pc l r, rest3)

private def buildDestTree (xs : List Nat) : DestTree :=
  let n := xs.length
  (buildDestTreeAux n n xs).1

def buildTrees (code : List UInt8) : InstrTree × DestTree :=
  let (es, ds) := scanCode code 0 0 [] []
  (buildInstrTree es, buildDestTree ds)

private theorem eq_of_blt_false {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) :
    a = b := by
  have hlt1 : ¬(a < b) := fun h => by rw [Nat.blt_eq.mpr h] at h1; cases h1
  have hlt2 : ¬(b < a) := fun h => by rw [Nat.blt_eq.mpr h] at h2; cases h2
  omega

private theorem scanCode_sound_aux (code : List UInt8) :
    ∀ (bs : List UInt8) (pc skip : Nat) (es : List (Nat × Instr)) (ds : List Nat),
      (∀ i, decode bs i = decode code (pc + i)) →
      (∀ k, k ∈ Dests.walk bs pc skip → k ∈ jumpdests code) →
      (∀ k ins, (k, ins) ∈ es → decode code k = ins) →
      (∀ k, k ∈ ds → k ∈ jumpdests code) →
      (∀ k ins, (k, ins) ∈ (scanCode bs pc skip es ds).1 → decode code k = ins) ∧
      (∀ k, k ∈ (scanCode bs pc skip es ds).2 → k ∈ jumpdests code)
  | [], _, _, _, _, _, _, hes, hds => ⟨hes, hds⟩
  | b :: rest, pc, skip + 1, es, ds, hdec, hwalk, hes, hds =>
    scanCode_sound_aux code rest (pc + 1) skip es ds
      (fun i => by rw [← decode_cons_succ b rest i, hdec (i + 1), show pc + (i + 1) = (pc + 1) + i by omega])
      (fun k hk => hwalk k (by rw [Dests.walk]; exact hk))
      hes hds
  | op :: rest, pc, 0, es, ds, hdec, hwalk, hes, hds =>
    scanCode_sound_aux code rest (pc + 1) (immediates0 op)
      ((pc, decode0 (op :: rest)) :: es)
      (if op == 0x5b then pc :: ds else ds)
      (fun i => by rw [← decode_cons_succ op rest i, hdec (i + 1), show pc + (i + 1) = (pc + 1) + i by omega])
      (fun k hk => by
        apply hwalk k
        rw [Dests.walk, ← immediates0_eq]
        split
        · exact List.mem_cons_of_mem _ hk
        · exact hk)
      (fun k ins hm => by
        rcases List.mem_cons.mp hm with hhead | htail
        · injection hhead with hk hins
          subst hk hins
          rw [decode0_eq, hdec 0, Nat.add_zero]
        · exact hes k ins htail)
      (fun k hm => by
        by_cases hop : op = 0x5b
        · have hb : (op == 0x5b) = true := beq_iff_eq.mpr hop
          rw [if_pos hb] at hm
          rcases List.mem_cons.mp hm with rfl | htail
          · apply hwalk k
            rw [Dests.walk, if_pos hop]
            exact List.mem_cons_self ..
          · exact hds k htail
        · have hb : (op == 0x5b) = false := beq_false_of_ne hop
          rw [if_neg (by simp [hb])] at hm
          exact hds k hm)

theorem scanCode_sound (code : List UInt8) :
    (∀ k ins, (k, ins) ∈ (scanCode code 0 0 [] []).1 → decode code k = ins) ∧
    (∀ k, k ∈ (scanCode code 0 0 [] []).2 → k ∈ jumpdests code) :=
  scanCode_sound_aux code code 0 0 [] []
    (fun i => by simp)
    (fun k hk => by rwa [Dests.jumpdests_eq])
    (fun _ _ h => nomatch h)
    (fun _ h => nomatch h)

private theorem buildInstrTreeAux_sound :
    ∀ (fuel n : Nat) (xs : List (Nat × Instr)),
      let res := buildInstrTreeAux fuel n xs
      (∀ pc ins, res.1.lookup pc = some ins → (pc, ins) ∈ xs) ∧
      (∀ x, x ∈ res.2 → x ∈ xs)
  | 0, _, _ => ⟨(fun _ _ h => nomatch h), (fun _ hx => hx)⟩
  | _ + 1, 0, _ => ⟨(fun _ _ h => nomatch h), (fun _ hx => hx)⟩
  | fuel + 1, n + 1, xs => by
    simp only [buildInstrTreeAux]
    have ihr := buildInstrTreeAux_sound fuel (n / 2) xs
    cases hr : buildInstrTreeAux fuel (n / 2) xs with
    | mk r rest1 =>
      rw [hr] at ihr
      cases rest1 with
      | nil => exact ⟨ihr.1, (fun _ hx => nomatch hx)⟩
      | cons head rest2 =>
        obtain ⟨k, v⟩ := head
        have ihl := buildInstrTreeAux_sound fuel (n - n / 2) rest2
        cases hl : buildInstrTreeAux fuel (n - n / 2) rest2 with
        | mk l rest3 =>
          rw [hl] at ihl
          dsimp only
          rw [hl]
          refine ⟨fun pc ins hlk => ?_, fun x hx => ihr.2 x (List.mem_cons_of_mem _ (ihl.2 x hx))⟩
          unfold InstrTree.lookup at hlk
          cases h1 : Nat.blt pc k
          · rw [h1] at hlk
            cases h2 : Nat.blt k pc
            · rw [h2] at hlk
              have hpk : pc = k := eq_of_blt_false h1 h2
              have hvi : v = ins := Option.some.inj hlk
              subst hpk hvi
              exact ihr.2 _ (List.mem_cons_self ..)
            · rw [h2] at hlk
              exact ihr.1 pc ins hlk
          · rw [h1] at hlk
            exact ihr.2 _ (List.mem_cons_of_mem _ (ihl.1 pc ins hlk))

private theorem buildDestTreeAux_sound :
    ∀ (fuel n : Nat) (xs : List Nat),
      let res := buildDestTreeAux fuel n xs
      (∀ pc, res.1.mem pc = true → pc ∈ xs) ∧
      (∀ x, x ∈ res.2 → x ∈ xs)
  | 0, _, _ => ⟨(fun _ h => nomatch h), (fun _ hx => hx)⟩
  | _ + 1, 0, _ => ⟨(fun _ h => nomatch h), (fun _ hx => hx)⟩
  | fuel + 1, n + 1, xs => by
    simp only [buildDestTreeAux]
    have ihr := buildDestTreeAux_sound fuel (n / 2) xs
    cases hr : buildDestTreeAux fuel (n / 2) xs with
    | mk r rest1 =>
      rw [hr] at ihr
      cases rest1 with
      | nil => exact ⟨ihr.1, (fun _ hx => nomatch hx)⟩
      | cons k rest2 =>
        have ihl := buildDestTreeAux_sound fuel (n - n / 2) rest2
        cases hl : buildDestTreeAux fuel (n - n / 2) rest2 with
        | mk l rest3 =>
          rw [hl] at ihl
          dsimp only
          rw [hl]
          refine ⟨fun pc hmem => ?_, fun x hx => ihr.2 x (List.mem_cons_of_mem _ (ihl.2 x hx))⟩
          unfold DestTree.mem at hmem
          cases h1 : Nat.blt pc k
          · rw [h1] at hmem
            cases h2 : Nat.blt k pc
            · have hpk : pc = k := eq_of_blt_false h1 h2
              subst hpk
              exact ihr.2 _ (List.mem_cons_self ..)
            · rw [h2] at hmem
              exact ihr.1 pc hmem
          · rw [h1] at hmem
            exact ihr.2 _ (List.mem_cons_of_mem _ (ihl.1 pc hmem))

theorem buildTrees_lookup_decode (code : List UInt8) {pc : Nat} {ins : Instr}
    (h : (buildTrees code).1.lookup pc = some ins) : decode code pc = ins := by
  have hmem := (buildInstrTreeAux_sound (scanCode code 0 0 [] []).1.length
    (scanCode code 0 0 [] []).1.length (scanCode code 0 0 [] []).1).1 pc ins h
  exact (scanCode_sound code).1 pc ins hmem

theorem buildTrees_mem_dests (code : List UInt8) {pc : Nat}
    (h : (buildTrees code).2.mem pc = true) : pc ∈ jumpdests code := by
  have hmem := (buildDestTreeAux_sound (scanCode code 0 0 [] []).2.length
    (scanCode code 0 0 [] []).2.length (scanCode code 0 0 [] []).2).1 pc h
  exact (scanCode_sound code).2 pc hmem

/-! ## Symbolic domain -/

def maxU256 : Nat := 2 ^ 256 - 1

inductive SymBool where
  | valZero
  | valNeZero
  | selEq (s : Nat)
  | selNe (s : Nat)
  | lenEq (n : Nat)
  | lenNe (n : Nat)
  | varLe (hi : Nat)
  | varGt (hi : Nat)
  deriving DecidableEq

def SymBool.neg : SymBool → SymBool
  | .valZero => .valNeZero
  | .valNeZero => .valZero
  | .selEq s => .selNe s
  | .selNe s => .selEq s
  | .lenEq n => .lenNe n
  | .lenNe n => .lenEq n
  | .varLe hi => .varGt hi
  | .varGt hi => .varLe hi

def SymBool.evalBool (call : Call) (v : Nat) : SymBool → Bool
  | .valZero => call.value.toNat == 0
  | .valNeZero => call.value.toNat != 0
  | .selEq s => (calldataload call.calldata 0 >>> 224).toNat == s
  | .selNe s => (calldataload call.calldata 0 >>> 224).toNat != s
  | .lenEq n => call.calldata.length == n
  | .lenNe n => call.calldata.length != n
  | .varLe hi => decide (v ≤ hi)
  | .varGt hi => decide (hi < v)

private theorem SymBool.evalBool_neg (call : Call) (v : Nat) (b : SymBool) :
    b.neg.evalBool call v = !(b.evalBool call v) := by
  cases b with
  | valZero | valNeZero | selEq _ | selNe _ | lenEq _ | lenNe _ =>
    simp [SymBool.neg, SymBool.evalBool, bne]
  | varLe hi =>
    simp only [SymBool.neg, SymBool.evalBool]
    by_cases h : v ≤ hi
    · have h2 : ¬ (hi < v) := by omega
      simp [h, h2]
    · have h2 : hi < v := by omega
      simp [h, h2]
  | varGt hi =>
    simp only [SymBool.neg, SymBool.evalBool]
    by_cases h : hi < v
    · have h2 : ¬ (v ≤ hi) := by omega
      simp [h, h2]
    · have h2 : v ≤ hi := by omega
      simp [h, h2]

inductive SymVal where
  | const (n : Nat)
  | callvalue
  | cdSize
  | cdSizeSub (n : Nat)
  | cd0
  | sel
  | affine (scale sub add : Nat)
  | bool (b : SymBool)
  deriving DecidableEq

structure PathCond where
  valZero : Option Bool
  selEq : Option Nat
  selNe : List Nat
  lenEq : Option Nat
  lenNe : List Nat
  varLo : Nat
  varHi : Nat
  deriving DecidableEq

def PathCond.init : PathCond :=
  { valZero := none, selEq := none, selNe := [], lenEq := none, lenNe := [],
    varLo := 0, varHi := maxU256 }

def PathCond.holds (cond : PathCond) (call : Call) (v : Nat) : Prop :=
  (∀ b, cond.valZero = some b → (call.value.toNat == 0) = b) ∧
  (∀ s, cond.selEq = some s → (calldataload call.calldata 0 >>> 224).toNat = s) ∧
  (∀ s, s ∈ cond.selNe → (calldataload call.calldata 0 >>> 224).toNat ≠ s) ∧
  (∀ n, cond.lenEq = some n → call.calldata.length = n) ∧
  (∀ n, n ∈ cond.lenNe → call.calldata.length ≠ n) ∧
  cond.varLo ≤ v ∧ v ≤ cond.varHi ∧ cond.varHi < 2 ^ 256

def PathCond.assume (cond : PathCond) : SymBool → Option PathCond
  | .valZero =>
    if cond.valZero == some false then none else some { cond with valZero := some true }
  | .valNeZero =>
    if cond.valZero == some true then none else some { cond with valZero := some false }
  | .selEq s =>
    if s ≥ 2 ^ 32 || cond.selNe.contains s then none
    else match cond.selEq with
      | some s' => if s == s' then some cond else none
      | none => some { cond with selEq := some s }
  | .selNe s =>
    match cond.selEq with
    | some s' => if s == s' then none else some cond
    | none => some { cond with selNe := s :: cond.selNe }
  | .lenEq n =>
    if cond.lenNe.contains n then none
    else match cond.lenEq with
      | some n' => if n == n' then some cond else none
      | none => some { cond with lenEq := some n }
  | .lenNe n =>
    match cond.lenEq with
    | some n' => if n == n' then none else some cond
    | none => some { cond with lenNe := n :: cond.lenNe }
  | .varLe hi =>
    let hi' := min cond.varHi hi
    if cond.varLo ≤ hi' then some { cond with varHi := hi' } else none
  | .varGt hi =>
    let lo' := max cond.varLo (hi + 1)
    if lo' ≤ cond.varHi then some { cond with varLo := lo' } else none

def SymVal.wf (cond : PathCond) : SymVal → Prop
  | .const n => n < 2 ^ 256
  | .callvalue => True
  | .cdSize => True
  | .cdSizeSub n => n < 2 ^ 256
  | .cd0 => True
  | .sel => True
  | .affine sc sub ad => sub ≤ cond.varLo ∧ sc * (cond.varHi - sub) + ad < 2 ^ 256
  | .bool _ => True

def SymVal.eval (call : Call) (v : Nat) : SymVal → Word
  | .const n => BitVec.ofNat 256 n
  | .callvalue => call.value
  | .cdSize => BitVec.ofNat 256 call.calldata.length
  | .cdSizeSub n => BitVec.ofNat 256 call.calldata.length - BitVec.ofNat 256 n
  | .cd0 => calldataload call.calldata 0
  | .sel => calldataload call.calldata 0 >>> 224
  | .affine sc sub ad => BitVec.ofNat 256 (sc * (v - sub) + ad)
  | .bool b => if b.evalBool call v then 1#256 else 0#256

private theorem SymVal.wf_mono {c1 c2 : PathCond} {sv : SymVal}
    (hwf : sv.wf c1) (hlo : c1.varLo ≤ c2.varLo) (hhi : c2.varHi ≤ c1.varHi) : sv.wf c2 := by
  cases sv with
  | affine sc sub ad =>
    obtain ⟨h1, h2⟩ := hwf
    have hsub : c2.varHi - sub ≤ c1.varHi - sub := by omega
    have hmul : sc * (c2.varHi - sub) ≤ sc * (c1.varHi - sub) := Nat.mul_le_mul_left sc hsub
    exact ⟨by omega, by omega⟩
  | _ => exact hwf

private theorem sel_lt_2_32 (cd : List UInt8) :
    (calldataload cd 0 >>> 224).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h := (calldataload cd 0).isLt
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem PathCond.assume_bounds {cond cond' : PathCond} {b : SymBool}
    (h : cond.assume b = some cond') :
    cond.varLo ≤ cond'.varLo ∧ cond'.varHi ≤ cond.varHi := by
  cases b with
  | valZero | valNeZero =>
    simp only [PathCond.assume] at h
    split at h
    · cases h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | selEq s =>
    simp only [PathCond.assume] at h
    split at h
    · cases h
    · cases h1 : cond.selEq with
      | none => rw [h1] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some s' =>
        rw [h1] at h; dsimp only at h
        split at h
        · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · cases h
  | selNe s =>
    simp only [PathCond.assume] at h
    cases h1 : cond.selEq with
    | none => rw [h1] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | some s' =>
      rw [h1] at h; dsimp only at h
      split at h
      · cases h
      · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | lenEq n =>
    simp only [PathCond.assume] at h
    split at h
    · cases h
    · cases h1 : cond.lenEq with
      | none => rw [h1] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some n' =>
        rw [h1] at h; dsimp only at h
        split at h
        · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · cases h
  | lenNe n =>
    simp only [PathCond.assume] at h
    cases h1 : cond.lenEq with
    | none => rw [h1] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | some n' =>
      rw [h1] at h; dsimp only at h
      split at h
      · cases h
      · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | varLe hi =>
    simp only [PathCond.assume] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.min_le_left _ _⟩
    · cases h
  | varGt hi =>
    simp only [PathCond.assume] at h
    split at h
    · cases h; exact ⟨Nat.le_max_left _ _, Nat.le_refl _⟩
    · cases h

private theorem PathCond.assume_sound {cond : PathCond} {b : SymBool} {call : Call} {v : Nat}
    (hc : cond.holds call v) (hb : b.evalBool call v = true) :
    ∃ cond', cond.assume b = some cond' ∧ cond'.holds call v := by
  obtain ⟨hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩ := hc
  cases b with
  | valZero =>
    simp only [SymBool.evalBool] at hb
    simp only [PathCond.assume]
    by_cases hcf : cond.valZero = some false
    · have := hvz false hcf; rw [hb] at this; cases this
    · have hbeq : (cond.valZero == some false) = false := beq_false_of_ne hcf
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun b' hb' => ?_, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
      cases hb'; exact hb
  | valNeZero =>
    simp only [SymBool.evalBool, bne_iff_ne, ne_eq] at hb
    have hzf : (call.value.toNat == 0) = false := beq_false_of_ne hb
    simp only [PathCond.assume]
    by_cases hct : cond.valZero = some true
    · have := hvz true hct; rw [hzf] at this; cases this
    · have hbeq : (cond.valZero == some true) = false := beq_false_of_ne hct
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun b' hb' => ?_, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
      cases hb'; exact hzf
  | selEq s =>
    simp only [SymBool.evalBool, beq_iff_eq] at hb
    have hlt32 : s < 2 ^ 32 := by rw [← hb]; exact sel_lt_2_32 call.calldata
    have hnotmem : cond.selNe.contains s = false := by
      cases hmem : cond.selNe.contains s
      · rfl
      · exfalso; exact hsne s (List.contains_iff_mem.mp hmem) hb
    have hge : decide (s ≥ 2 ^ 32) = false := decide_eq_false (by omega)
    simp only [PathCond.assume, hge, hnotmem, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases h1 : cond.selEq with
    | none =>
      refine ⟨_, rfl, hvz, fun s' hs' => ?_, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
      cases hs'; exact hb
    | some s' =>
      have hs' := hseq s' h1
      have heq : s = s' := by omega
      simp only [heq, beq_self_eq_true, ↓reduceIte]
      exact ⟨cond, rfl, hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
  | selNe s =>
    simp only [SymBool.evalBool, bne_iff_ne, ne_eq] at hb
    simp only [PathCond.assume]
    cases h1 : cond.selEq with
    | none =>
      refine ⟨_, rfl, hvz, (fun _ h => nomatch h), (fun s' hs' => ?_), hleq, hlne, hvlo, hvhi, hvhi256⟩
      rcases List.mem_cons.mp hs' with rfl | htail
      · exact hb
      · exact hsne s' htail
    | some s' =>
      have hs' := hseq s' h1
      have hne : (s == s') = false := beq_false_of_ne (by omega)
      dsimp only; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨cond, rfl, hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
  | lenEq n =>
    simp only [SymBool.evalBool, beq_iff_eq] at hb
    have hnotmem : cond.lenNe.contains n = false := by
      cases hmem : cond.lenNe.contains n
      · rfl
      · exfalso; exact hlne n (List.contains_iff_mem.mp hmem) hb
    simp only [PathCond.assume, hnotmem, Bool.false_eq_true, ↓reduceIte]
    cases h1 : cond.lenEq with
    | none =>
      refine ⟨_, rfl, hvz, hseq, hsne, fun n' hn' => ?_, hlne, hvlo, hvhi, hvhi256⟩
      cases hn'; exact hb
    | some n' =>
      have hn' := hleq n' h1
      have heq : n = n' := by omega
      simp only [heq, beq_self_eq_true, ↓reduceIte]
      exact ⟨cond, rfl, hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
  | lenNe n =>
    simp only [SymBool.evalBool, bne_iff_ne, ne_eq] at hb
    simp only [PathCond.assume]
    cases h1 : cond.lenEq with
    | none =>
      refine ⟨_, rfl, hvz, hseq, hsne, (fun _ h => nomatch h), (fun n' hn' => ?_), hvlo, hvhi, hvhi256⟩
      rcases List.mem_cons.mp hn' with rfl | htail
      · exact hb
      · exact hlne n' htail
    | some n' =>
      have hn' := hleq n' h1
      have hne : (n == n') = false := beq_false_of_ne (by omega)
      dsimp only; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨cond, rfl, hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, hvhi256⟩
  | varLe hi =>
    simp only [SymBool.evalBool, decide_eq_true_eq] at hb
    simp only [PathCond.assume]
    have hle : cond.varLo ≤ min cond.varHi hi := by omega
    rw [if_pos hle]
    refine ⟨_, rfl, hvz, hseq, hsne, hleq, hlne, hvlo, Nat.le_min.mpr ⟨hvhi, hb⟩,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hvhi256⟩
  | varGt hi =>
    simp only [SymBool.evalBool, decide_eq_true_eq] at hb
    simp only [PathCond.assume]
    have hle : max cond.varLo (hi + 1) ≤ cond.varHi := by omega
    rw [if_pos hle]
    exact ⟨_, rfl, hvz, hseq, hsne, hleq, hlne, Nat.max_le.mpr ⟨hvlo, hb⟩, hvhi, hvhi256⟩

/-! ## Symbolic arithmetic and comparison operations -/

def symAdd (cond : PathCond) : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const ((a + b) % 2 ^ 256))
  | .affine sc sub ad, .const k | .const k, .affine sc sub ad =>
    if sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad + k < 2 ^ 256 then
      some (.affine sc sub (ad + k))
    else none
  | _, _ => none

def symSub (cond : PathCond) : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const (if b ≤ a then a - b else 2 ^ 256 + a - b))
  | .cdSize, .const n => some (.cdSizeSub n)
  | .affine sc sub ad, .const k =>
    if k ≤ ad && sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad < 2 ^ 256 then
      some (.affine sc sub (ad - k))
    else if sc == 1 && ad == 0 && sub + k ≤ cond.varLo && cond.varHi - (sub + k) < 2 ^ 256 then
      some (.affine 1 (sub + k) 0)
    else none
  | _, _ => none

def symMul (cond : PathCond) : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const ((a * b) % 2 ^ 256))
  | .affine sc sub ad, .const m | .const m, .affine sc sub ad =>
    if m == 0 then some (.const 0)
    else if sub ≤ cond.varLo && (sc * m) * (cond.varHi - sub) + ad * m < 2 ^ 256 then
      some (.affine (sc * m) sub (ad * m))
    else none
  | _, _ => none

def symEq : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const (if a == b then 1 else 0))
  | .sel, .const s | .const s, .sel => some (.bool (.selEq s))
  | .bool b, .const 0 | .const 0, .bool b => some (.bool b.neg)
  | .bool b, .const 1 | .const 1, .bool b => some (.bool b)
  | .cdSize, .const n | .const n, .cdSize => some (.bool (.lenEq n))
  | .cdSizeSub n, .const 0 | .const 0, .cdSizeSub n => some (.bool (.lenEq n))
  | .callvalue, .const 0 | .const 0, .callvalue => some (.bool .valZero)
  | _, _ => none

def symIsZero : SymVal → Option SymVal
  | .const a => some (.const (if a == 0 then 1 else 0))
  | .bool b => some (.bool b.neg)
  | .callvalue => some (.bool .valZero)
  | .cdSizeSub n => some (.bool (.lenEq n))
  | _ => none

/-- Symbolic `GT(a, b)`, i.e. `b < a`. -/
def symGt (cond : PathCond) : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const (if b < a then 1 else 0))
  | .affine sc sub ad, .const c =>
    if sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad < 2 ^ 256 then
      if sc == 0 then some (.const (if c < ad then 1 else 0))
      else if c < ad then some (.const 1)
      else some (.bool (.varGt (sub + (c - ad) / sc)))
    else none
  | .const c, .affine sc sub ad =>
    if sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad < 2 ^ 256 then
      if sc == 0 then some (.const (if ad < c then 1 else 0))
      else if c ≤ ad then some (.const 0)
      else some (.bool (.varLe (sub + (c - 1 - ad) / sc)))
    else none
  | _, _ => none

private theorem lt_mul_iff_div_lt (d s q : Nat) (hs : 0 < s) : d < s * q ↔ d / s < q := by
  constructor
  · intro h
    cases Nat.lt_or_ge (d / s) q with
    | inl hlt => exact hlt
    | inr hle =>
      have h2 : s * q ≤ s * (d / s) := Nat.mul_le_mul_left s hle
      have h3 : s * (d / s) ≤ d := Nat.mul_div_le d s
      omega
  · intro h
    have h1 : d / s + 1 ≤ q := h
    have h2 : s * (d / s + 1) ≤ s * q := Nat.mul_le_mul_left s h1
    have h3 := Nat.div_add_mod d s
    have h4 : d % s < s := Nat.mod_lt d hs
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

private theorem mul_le_iff_le_div (d s q : Nat) (hs : 0 < s) : s * q ≤ d ↔ q ≤ d / s := by
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hs).symm

private theorem symAdd_affine_const_sound {cond : PathCond} {sc sub ad k : Nat} {r : SymVal}
    {call : Call} {v : Nat} (hc : cond.holds call v) (hk : k < 2 ^ 256)
    (h : (if sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad + k < 2 ^ 256 then
            some (SymVal.affine sc sub (ad + k))
          else none) = some r) :
    r.wf cond ∧
    r.eval call v = (SymVal.affine sc sub ad).eval call v + (SymVal.const k).eval call v := by
  obtain ⟨_, _, _, _, _, hvlo, hvhi, _⟩ := hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · rename_i hok
    cases h
    obtain ⟨hsub, hlt⟩ := hok
    refine ⟨⟨hsub, by omega⟩, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have h1 : sc * (v - sub) ≤ sc * (cond.varHi - sub) := Nat.mul_le_mul_left sc (by omega)
    simp only [SymVal.eval, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

private theorem symAdd_sound {cond : PathCond} {a b r : SymVal} {call : Call} {v : Nat}
    (hc : cond.holds call v) (ha : a.wf cond) (hb : b.wf cond)
    (h : symAdd cond a b = some r) :
    r.wf cond ∧ r.eval call v = a.eval call v + b.eval call v := by
  cases a <;> cases b <;> simp only [symAdd] at h <;> try cases h
  · rename_i x y
    simp only [SymVal.wf] at ha hb ⊢
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp [SymVal.eval, BitVec.toNat_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · have ⟨hw, he⟩ := symAdd_affine_const_sound hc ha h
    exact ⟨hw, by rw [he, BitVec.add_comm]⟩
  · exact symAdd_affine_const_sound hc hb h

private theorem symSub_sound {cond : PathCond} {a b r : SymVal} {call : Call} {v : Nat}
    (hc : cond.holds call v) (ha : a.wf cond) (hb : b.wf cond)
    (h : symSub cond a b = some r) :
    r.wf cond ∧ r.eval call v = a.eval call v - b.eval call v := by
  obtain ⟨_, _, _, _, _, hvlo, hvhi, _⟩ := hc
  cases a <;> cases b <;> simp only [symSub] at h <;> try cases h
  · rename_i x y
    simp only [SymVal.wf] at ha hb ⊢
    by_cases hle : y ≤ x
    · simp only [hle, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [SymVal.eval, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show x - y < 2 ^ 256 by omega)]
      have : 2 ^ 256 - y + x = 2 ^ 256 + (x - y) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [SymVal.eval, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show 2 ^ 256 + x - y < 2 ^ 256 by omega)]
      have : 2 ^ 256 - y + x = 2 ^ 256 + x - y := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  · exact ⟨hb, rfl⟩
  · rename_i sc sub ad k
    simp only [SymVal.wf] at ha hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hok
      cases h
      obtain ⟨⟨hkad, hsub⟩, hlt⟩ := hok
      have h1 : sc * (v - sub) ≤ sc * (cond.varHi - sub) := Nat.mul_le_mul_left sc (by omega)
      refine ⟨⟨hsub, by omega⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [SymVal.eval, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hltA : sc * (v - sub) + ad < 2 ^ 256 := by omega
      have hltR : sc * (v - sub) + (ad - k) < 2 ^ 256 := by omega
      rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hltR]
      omega
    · split at h
      · rename_i hok
        cases h
        obtain ⟨⟨⟨rfl, rfl⟩, hsubk⟩, hlt⟩ := hok
        refine ⟨⟨hsubk, by omega⟩, ?_⟩
        apply BitVec.eq_of_toNat_eq
        simp only [SymVal.eval, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.one_mul, Nat.add_zero]
        have hlt1 : v - sub < 2 ^ 256 := by omega
        have hlt2 : v - (sub + k) < 2 ^ 256 := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt2]
        omega
      · cases h

private theorem symMul_affine_const_sound {cond : PathCond} {sc sub ad m : Nat} {r : SymVal}
    {call : Call} {v : Nat} (hc : cond.holds call v)
    (haff : (SymVal.affine sc sub ad).wf cond) (hm : m < 2 ^ 256)
    (h : (if (m == 0) = true then some (SymVal.const 0)
          else if sub ≤ cond.varLo && (sc * m) * (cond.varHi - sub) + ad * m < 2 ^ 256 then
            some (SymVal.affine (sc * m) sub (ad * m))
          else none) = some r) :
    r.wf cond ∧
    r.eval call v = (SymVal.affine sc sub ad).eval call v * (SymVal.const m).eval call v := by
  obtain ⟨_, _, _, _, _, hvlo, hvhi, _⟩ := hc
  simp only [SymVal.wf] at haff
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split at h
  · rename_i hm0; subst hm0; cases h
    exact ⟨show (0 : Nat) < 2 ^ 256 by decide, by simp [SymVal.eval]⟩
  · split at h
    · rename_i hok; cases h
      obtain ⟨hsub, hlt⟩ := hok
      refine ⟨⟨hsub, hlt⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      have h1 : sc * m * (v - sub) ≤ sc * m * (cond.varHi - sub) :=
        Nat.mul_le_mul_left (sc * m) (by omega)
      have h2 : sc * (v - sub) ≤ sc * (cond.varHi - sub) :=
        Nat.mul_le_mul_left sc (by omega)
      have hdist : (sc * (v - sub) + ad) * m = sc * m * (v - sub) + ad * m := by
        rw [Nat.add_mul, Nat.mul_right_comm]
      have hltA : sc * (v - sub) + ad < 2 ^ 256 := by omega
      have hltR : sc * m * (v - sub) + ad * m < 2 ^ 256 := by omega
      simp only [SymVal.eval, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hltA, hdist, Nat.mod_eq_of_lt hltR]
    · cases h

private theorem symMul_sound {cond : PathCond} {a b r : SymVal} {call : Call} {v : Nat}
    (hc : cond.holds call v) (ha : a.wf cond) (hb : b.wf cond)
    (h : symMul cond a b = some r) :
    r.wf cond ∧ r.eval call v = a.eval call v * b.eval call v := by
  cases a <;> cases b <;> simp only [symMul] at h <;> try cases h
  · simp only [SymVal.wf] at ha hb ⊢
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp [SymVal.eval, BitVec.toNat_mul, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · have ⟨hw, he⟩ := symMul_affine_const_sound hc hb ha h
    exact ⟨hw, by rw [he, BitVec.mul_comm]⟩
  · exact symMul_affine_const_sound hc ha hb h

private theorem bitvec_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (BitVec.ofNat 256 a = BitVec.ofNat 256 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro h; subst h; rfl

private theorem sub_eq_zero_iff_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (BitVec.ofNat 256 a - BitVec.ofNat 256 b = 0#256) ↔ a = b := by
  constructor
  · intro h
    by_cases heq : a = b
    · exact heq
    · exact absurd h (sub_ne_zero ha hb heq)
  · intro h; subst h; simp

private theorem symEq_sound {cond : PathCond} {a b r : SymVal} {call : Call} {v : Nat}
    (hvalid : call.Valid) (ha : a.wf cond) (hb : b.wf cond)
    (h : symEq a b = some r) :
    r.wf cond ∧ r.eval call v = (if a.eval call v = b.eval call v then 1#256 else 0#256) := by
  cases a <;> cases b <;> simp only [symEq] at h <;> try cases h
  · rename_i x y
    simp only [SymVal.wf] at ha hb ⊢
    refine ⟨by split <;> decide, ?_⟩
    simp only [SymVal.eval, bitvec_ofNat_eq_iff ha hb]
    by_cases hxy : x = y <;> simp [hxy]
  · rename_i x
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool]
      by_cases hv : call.value = 0#256
      · simp [hv]
      · have hne : call.value.toNat ≠ 0 := fun hz => hv (BitVec.eq_of_toNat_eq (by simpa using hz))
        have hne' : ¬ (0#256 = call.value) := fun he => hv he.symm
        simp [hne', hne]
    | succ _ => cases h
  · rename_i n
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool, bitvec_ofNat_eq_iff ha hvalid]
    by_cases hne : call.calldata.length = n
    · simp [hne]
    · have hne' : ¬ (n = call.calldata.length) := fun he => hne he.symm
      simp [hne, hne']
  · rename_i x n
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool]
      have hiff := sub_eq_zero_iff_eq hvalid hb
      by_cases hln : call.calldata.length = n
      · simp [hln]
      · have h0 : ¬ (BitVec.ofNat 256 call.calldata.length - BitVec.ofNat 256 n = 0#256) := fun hc => hln (hiff.mp hc)
        have h0' : ¬ (0#256 = BitVec.ofNat 256 call.calldata.length - BitVec.ofNat 256 n) := fun hc => h0 hc.symm
        simp [hln, h0']
    | succ _ => cases h
  · rename_i s
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool]
    have hiff : (BitVec.ofNat 256 s = calldataload call.calldata 0 >>> 224) ↔
        (calldataload call.calldata 0 >>> 224).toNat = s := by
      constructor
      · intro he; have := congrArg BitVec.toNat he; simpa [Nat.mod_eq_of_lt ha] using this.symm
      · intro he; apply BitVec.eq_of_toNat_eq; simpa [Nat.mod_eq_of_lt ha] using he.symm
    by_cases hs : (calldataload call.calldata 0 >>> 224).toNat = s
    · simp only [hs, hiff.mpr hs, ↓reduceIte, beq_self_eq_true]
    · simp only [hs, hiff, ↓reduceIte, beq_false_of_ne hs, Bool.false_eq_true]
  · rename_i x sb
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool_neg]
      by_cases hbv : sb.evalBool call v = true <;> simp [hbv]
    | succ x' =>
      cases x' with
      | zero =>
        cases h
        refine ⟨trivial, ?_⟩
        simp only [SymVal.eval]
        by_cases hbv : sb.evalBool call v = true <;> simp [hbv]
      | succ _ => cases h
  · rename_i x
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool]
      by_cases hv : call.value = 0#256
      · simp [hv]
      · have hne : call.value.toNat ≠ 0 := fun hz => hv (BitVec.eq_of_toNat_eq (by simpa using hz))
        simp [hv, hne]
    | succ _ => cases h
  · rename_i n
    simp only [SymVal.wf] at hb
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool, bitvec_ofNat_eq_iff hvalid hb]
    by_cases hln : call.calldata.length = n <;> simp [hln]
  · rename_i n x
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool]
      have hiff := sub_eq_zero_iff_eq hvalid ha
      by_cases hln : call.calldata.length = n
      · simp [hln]
      · have h0 : ¬ (BitVec.ofNat 256 call.calldata.length - BitVec.ofNat 256 n = 0#256) := fun hc => hln (hiff.mp hc)
        simp [hln, h0]
    | succ _ => cases h
  · rename_i s
    simp only [SymVal.wf] at hb
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool]
    have hiff : (calldataload call.calldata 0 >>> 224 = BitVec.ofNat 256 s) ↔
        (calldataload call.calldata 0 >>> 224).toNat = s := by
      constructor
      · intro he; have := congrArg BitVec.toNat he; simpa [Nat.mod_eq_of_lt hb] using this
      · intro he; apply BitVec.eq_of_toNat_eq; simpa [Nat.mod_eq_of_lt hb] using he
    by_cases hs : (calldataload call.calldata 0 >>> 224).toNat = s
    · simp only [hiff.mpr hs, ↓reduceIte]; simp [Nat.mod_eq_of_lt hb]
    · simp only [hs, hiff, ↓reduceIte, beq_false_of_ne hs, Bool.false_eq_true]
  · rename_i sb x
    cases x with
    | zero =>
      cases h
      refine ⟨trivial, ?_⟩
      simp only [SymVal.eval, SymBool.evalBool_neg]
      by_cases hbv : sb.evalBool call v = true <;> simp [hbv]
    | succ x' =>
      cases x' with
      | zero =>
        cases h
        refine ⟨trivial, ?_⟩
        simp only [SymVal.eval]
        by_cases hbv : sb.evalBool call v = true <;> simp [hbv]
      | succ _ => cases h

private theorem symIsZero_sound {cond : PathCond} {a r : SymVal} {call : Call} {v : Nat}
    (hvalid : call.Valid) (ha : a.wf cond) (h : symIsZero a = some r) :
    r.wf cond ∧ r.eval call v = (if a.eval call v = 0#256 then 1#256 else 0#256) := by
  cases a <;> simp only [symIsZero] at h <;> try cases h
  · rename_i x
    simp only [SymVal.wf] at ha ⊢
    refine ⟨by split <;> decide, ?_⟩
    have hiff := bitvec_ofNat_eq_iff ha (by decide : 0 < 2 ^ 256)
    simp only [SymVal.eval]
    by_cases hx : x = 0 <;> simp [hx, hiff]
  · refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool]
    by_cases hv : call.value = 0#256
    · simp [hv]
    · have hne : call.value.toNat ≠ 0 := fun hz => hv (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [hv, hne]
  · rename_i n
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool]
    have hiff := sub_eq_zero_iff_eq hvalid ha
    by_cases hln : call.calldata.length = n
    · simp [hln]
    · have h0 : ¬ (BitVec.ofNat 256 call.calldata.length - BitVec.ofNat 256 n = 0#256) := fun hc => hln (hiff.mp hc)
      simp [hln, h0]
  · rename_i sb
    refine ⟨trivial, ?_⟩
    simp only [SymVal.eval, SymBool.evalBool_neg]
    by_cases hbv : sb.evalBool call v = true <;> simp [hbv]

private theorem symGt_sound {cond : PathCond} {a b r : SymVal} {call : Call} {v : Nat}
    (hc : cond.holds call v) (ha : a.wf cond) (hb : b.wf cond)
    (h : symGt cond a b = some r) :
    r.wf cond ∧ r.eval call v = (if b.eval call v < a.eval call v then 1#256 else 0#256) := by
  obtain ⟨_, _, _, _, _, hvlo, hvhi, _⟩ := hc
  cases a <;> cases b <;> simp only [symGt] at h <;> try cases h
  · rename_i x y
    simp only [SymVal.wf] at ha hb ⊢
    refine ⟨by split <;> decide, ?_⟩
    simp only [SymVal.eval, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    by_cases hlt : y < x <;> simp [hlt]
  · rename_i c sc sub ad
    simp only [SymVal.wf] at ha hb
    obtain ⟨hsub, hlt256⟩ := hb
    have hcond : (decide (sub ≤ cond.varLo) && decide (sc * (cond.varHi - sub) + ad < 2 ^ 256)) = true := by
      simp [hsub, hlt256]
    rw [if_pos hcond] at h
    have h1 : sc * (v - sub) ≤ sc * (cond.varHi - sub) := Nat.mul_le_mul_left sc (by omega)
    have hval : (BitVec.ofNat 256 (sc * (v - sub) + ad) < BitVec.ofNat 256 c) ↔
        sc * (v - sub) + ad < c := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show sc * (v - sub) + ad < 2 ^ 256 by omega)]
    by_cases hsc : sc = 0
    · subst hsc
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases h
      refine ⟨by simp only [SymVal.wf]; split <;> decide, ?_⟩
      simp only [SymVal.eval, Nat.zero_mul, Nat.zero_add] at hval ⊢
      by_cases had : ad < c
      · simp [had, hval.mpr had]
      · simp [had, hval]
    · have hsc_pos : 0 < sc := by omega
      have hscb : (sc == 0) = false := beq_false_of_ne hsc
      simp only [hscb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcad : c ≤ ad
      · rw [if_pos hcad] at h; cases h
        refine ⟨show (0 : Nat) < 2 ^ 256 by decide, ?_⟩
        have hnot : ¬ (sc * (v - sub) + ad < c) := by omega
        simp [SymVal.eval, hval, hnot]
      · rw [if_neg hcad] at h; cases h
        refine ⟨trivial, ?_⟩
        simp only [SymVal.eval, SymBool.evalBool, hval]
        have hiff : sc * (v - sub) + ad < c ↔ v ≤ sub + (c - 1 - ad) / sc := by
          have h1' : sc * (v - sub) + ad < c ↔ sc * (v - sub) ≤ c - 1 - ad := by omega
          rw [h1', mul_le_iff_le_div (c - 1 - ad) sc (v - sub) hsc_pos]
          omega
        by_cases hp : v ≤ sub + (c - 1 - ad) / sc
        · simp [hp, hiff.mpr hp]
        · simp [hp, hiff]
  · rename_i sc sub ad c
    simp only [SymVal.wf] at ha hb
    obtain ⟨hsub, hlt256⟩ := ha
    have hcond : (decide (sub ≤ cond.varLo) && decide (sc * (cond.varHi - sub) + ad < 2 ^ 256)) = true := by
      simp [hsub, hlt256]
    rw [if_pos hcond] at h
    have h1 : sc * (v - sub) ≤ sc * (cond.varHi - sub) := Nat.mul_le_mul_left sc (by omega)
    have hval : (BitVec.ofNat 256 c < BitVec.ofNat 256 (sc * (v - sub) + ad)) ↔
        c < sc * (v - sub) + ad := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show sc * (v - sub) + ad < 2 ^ 256 by omega)]
    by_cases hsc : sc = 0
    · subst hsc
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases h
      refine ⟨by simp only [SymVal.wf]; split <;> decide, ?_⟩
      simp only [SymVal.eval, Nat.zero_mul, Nat.zero_add] at hval ⊢
      by_cases hcad : c < ad
      · simp [hcad, hval.mpr hcad]
      · simp [hcad, hval]
    · have hsc_pos : 0 < sc := by omega
      have hscb : (sc == 0) = false := beq_false_of_ne hsc
      simp only [hscb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcad : c < ad
      · rw [if_pos hcad] at h; cases h
        refine ⟨show (1 : Nat) < 2 ^ 256 by decide, ?_⟩
        have hyes : c < sc * (v - sub) + ad := by omega
        simp [SymVal.eval, hval, hyes]
      · rw [if_neg hcad] at h; cases h
        refine ⟨trivial, ?_⟩
        simp only [SymVal.eval, SymBool.evalBool, hval]
        have hiff : c < sc * (v - sub) + ad ↔ sub + (c - ad) / sc < v := by
          have h1' : c < sc * (v - sub) + ad ↔ c - ad < sc * (v - sub) := by omega
          rw [h1', lt_mul_iff_div_lt (c - ad) sc (v - sub) hsc_pos]
          omega
        by_cases hp : sub + (c - ad) / sc < v
        · simp [hp, hiff.mpr hp]
        · simp [hp, hiff]

/-! ## Goals and terminal condition checking -/

inductive Goal where
  | pure (selNat : Nat) (summary : Summary)
  | stored (offset maxInput : Nat)
  deriving DecidableEq

def Goal.isStored : Goal → Bool
  | .stored _ _ => true
  | .pure _ _ => false

def getSelNat : Nat := Spec.beNat Spec.getSelector
def incSelNat : Nat := Spec.beNat Spec.incrementSelector

def matchAffine (cond : PathCond) (sv : SymVal) (wScale wSub wAdd : Nat) : Bool :=
  match sv with
  | .affine sc sub ad =>
    sub ≤ cond.varLo && sc * (cond.varHi - sub) + ad < 2 ^ 256 &&
    ((sc == wScale && sub == wSub && ad == wAdd) ||
     (cond.varLo == cond.varHi && wSub ≤ cond.varLo &&
       sc * (cond.varLo - sub) + ad == wScale * (cond.varLo - wSub) + wAdd))
  | .const c =>
    c < 2 ^ 256 && cond.varLo == cond.varHi && wSub ≤ cond.varLo &&
    c == wScale * (cond.varLo - wSub) + wAdd
  | _ => false

def matchPureSummary (s : Summary) (cond : PathCond) (sv : SymVal) : Bool :=
  match s with
  | .offset _ off _ => matchAffine cond sv 1 0 off
  | .piecewise t a m _ =>
    if cond.varHi < t then matchAffine cond sv 1 0 a
    else if t ≤ cond.varLo then matchAffine cond sv m t 0
    else false

def Goal.impliesRevert (goal : Goal) (cond : PathCond) : Bool :=
  match goal with
  | .pure selNat s =>
    cond.valZero == some false ||
    cond.selNe.contains selNat ||
    (match cond.selEq with | some x => x != selNat | none => false) ||
    cond.lenNe.contains 36 ||
    (match cond.lenEq with | some x => x != 36 | none => false) ||
    s.maxInput < cond.varLo
  | .stored _ maxIn =>
    let notGet := cond.selNe.contains getSelNat ||
      (match cond.selEq with | some x => x != getSelNat | none => false)
    let notInc := cond.selNe.contains incSelNat ||
      (match cond.selEq with | some x => x != incSelNat | none => false)
    cond.valZero == some false ||
    cond.lenNe.contains 4 ||
    (match cond.lenEq with | some x => x != 4 | none => false) ||
    (notGet && notInc) ||
    (cond.selEq == some getSelNat && 255 < cond.varLo) ||
    (cond.selEq == some incSelNat && maxIn < cond.varLo) ||
    255 < cond.varLo

def Goal.checkReturn (goal : Goal) (cond : PathCond) (mem0 slot0 : Option SymVal)
    (retOff retLen : SymVal) : Bool :=
  match goal with
  | .pure selNat s =>
    slot0.isNone &&
    retOff == .const 0 && retLen == .const 32 &&
    cond.valZero == some true &&
    cond.selEq == some selNat &&
    cond.lenEq == some 36 &&
    cond.varHi ≤ s.maxInput &&
    match mem0 with
    | some sv => matchPureSummary s cond sv
    | none => false
  | .stored k maxIn =>
    cond.valZero == some true &&
    cond.lenEq == some 4 &&
    if cond.selEq == some getSelNat then
      slot0.isNone && retOff == .const 0 && retLen == .const 32 &&
      cond.varHi ≤ 255 &&
      match mem0 with
      | some sv => matchAffine cond sv 1 0 0
      | none => false
    else if cond.selEq == some incSelNat then
      retOff == .const 0 && retLen == .const 0 &&
      cond.varHi ≤ maxIn &&
      match slot0 with
      | some sv => matchAffine cond sv 1 0 k
      | none => false
    else false

/-! ## Symbolic executor -/

structure SymState where
  pc : Nat
  stack : List SymVal
  mem0 : Option SymVal
  slot0 : Option SymVal
  cond : PathCond

def SymState.init : SymState :=
  { pc := 0, stack := [], mem0 := none, slot0 := none, cond := PathCond.init }

def branchCond : SymVal → Option SymBool
  | .callvalue => some .valNeZero
  | .cdSizeSub n => some (.lenNe n)
  | .bool b => some b
  | _ => none

def symExec (it : InstrTree) (dt : DestTree) (goal : Goal) : Nat → SymState → Bool
  | 0, _ => false
  | fuel + 1, st =>
    match it.lookup st.pc with
    | none => false
    | some ins =>
      match ins with
      | .jumpdest =>
        symExec it dt goal fuel { st with pc := st.pc + 1 }
      | .push w val =>
        if st.stack.length < 1024 then
          symExec it dt goal fuel { st with pc := st.pc + 1 + w, stack := .const val.toNat :: st.stack }
        else false
      | .callvalue =>
        if st.stack.length < 1024 then
          symExec it dt goal fuel { st with pc := st.pc + 1, stack := .callvalue :: st.stack }
        else false
      | .calldatasize =>
        if st.stack.length < 1024 then
          symExec it dt goal fuel { st with pc := st.pc + 1, stack := .cdSize :: st.stack }
        else false
      | .calldataload =>
        match st.stack with
        | .const off :: r =>
          if off == 0 then
            symExec it dt goal fuel { st with pc := st.pc + 1, stack := .cd0 :: r }
          else if off == 4 && !goal.isStored then
            symExec it dt goal fuel { st with pc := st.pc + 1, stack := .affine 1 0 0 :: r }
          else false
        | _ => false
      | .shr =>
        match st.stack with
        | .const sh :: .cd0 :: r =>
          if sh == 224 then
            symExec it dt goal fuel { st with pc := st.pc + 1, stack := .sel :: r }
          else false
        | .const sh :: .const x :: r =>
          symExec it dt goal fuel { st with pc := st.pc + 1, stack := .const (x >>> sh) :: r }
        | _ => false
      | .pop =>
        match st.stack with
        | _ :: r => symExec it dt goal fuel { st with pc := st.pc + 1, stack := r }
        | [] => false
      | .dup n =>
        if st.stack.length < 1024 then
          match st.stack[n - 1]? with
          | some a => symExec it dt goal fuel { st with pc := st.pc + 1, stack := a :: st.stack }
          | none => false
        else false
      | .swap n =>
        match st.stack, st.stack[n]? with
        | a :: r, some b =>
          symExec it dt goal fuel { st with pc := st.pc + 1, stack := b :: r.set (n - 1) a }
        | _, _ => false
      | .add =>
        match st.stack with
        | a :: b :: r =>
          match symAdd st.cond a b with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .sub =>
        match st.stack with
        | a :: b :: r =>
          match symSub st.cond a b with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .mul =>
        match st.stack with
        | a :: b :: r =>
          match symMul st.cond a b with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .eq =>
        match st.stack with
        | a :: b :: r =>
          match symEq a b with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .iszero =>
        match st.stack with
        | a :: r =>
          match symIsZero a with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .gt =>
        match st.stack with
        | a :: b :: r =>
          match symGt st.cond a b with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .lt =>
        match st.stack with
        | a :: b :: r =>
          match symGt st.cond b a with
          | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => false
        | _ => false
      | .mstore =>
        match st.stack with
        | .const 0 :: val :: r =>
          symExec it dt goal fuel { st with pc := st.pc + 1, stack := r, mem0 := some val }
        | _ => false
      | .sload =>
        match st.stack with
        | .const 0 :: r =>
          if goal.isStored then
            let v := st.slot0.getD (.affine 1 0 0)
            symExec it dt goal fuel { st with pc := st.pc + 1, stack := v :: r }
          else false
        | _ => false
      | .sstore =>
        match st.stack with
        | .const 0 :: val :: r =>
          if goal.isStored then
            symExec it dt goal fuel { st with pc := st.pc + 1, stack := r, slot0 := some val }
          else false
        | _ => false
      | .jump =>
        match st.stack with
        | .const d :: r =>
          if dt.mem d then
            symExec it dt goal fuel { st with pc := d, stack := r }
          else false
        | _ => false
      | .jumpi =>
        match st.stack with
        | .const d :: c :: r =>
          if dt.mem d then
            match c with
            | .const 0 =>
              symExec it dt goal fuel { st with pc := st.pc + 1, stack := r }
            | .const _ =>
              symExec it dt goal fuel { st with pc := d, stack := r }
            | _ =>
              match branchCond c with
              | none => false
              | some b =>
                let takenOk := match st.cond.assume b with
                  | none => true
                  | some cT => symExec it dt goal fuel { st with pc := d, stack := r, cond := cT }
                let fallOk := match st.cond.assume b.neg with
                  | none => true
                  | some cF => symExec it dt goal fuel { st with pc := st.pc + 1, stack := r, cond := cF }
                takenOk && fallOk
          else false
        | _ => false
      | .revert =>
        match st.stack with
        | .const 0 :: .const 0 :: _ => goal.impliesRevert st.cond
        | _ => false
      | .return_ =>
        match st.stack with
        | off :: len :: _ => goal.checkReturn st.cond st.mem0 st.slot0 off len
        | _ => false
      | _ => false

/-! ## Top-level computable checkers -/

def verifyPure (code sel : List UInt8) (f : Func) (fuel : Nat) : Bool :=
  if sel.length != 4 then false
  else match analyze f with
    | none => false
    | some summary =>
      let (it, dt) := buildTrees code
      symExec it dt (.pure (Spec.beNat sel) summary) fuel SymState.init

def verifyStored (code : List UInt8) (f : Func) (fuel : Nat) : Bool :=
  if f.ty != .u8 then false
  else match analyze f with
    | some (.offset .u8 k maxIn) =>
      let (it, dt) := buildTrees code
      symExec it dt (.stored k maxIn) fuel SymState.init
    | _ => false

def verifyCreate (creation runtime : List UInt8) : Bool :=
  runtime.length < 256 && creation == Proof.deployer runtime

/-! ## Return-leaf collection for single-pass mismatch inference -/

/-- Collect all reachable `RETURN` leaves `(cond, mem0, slot0)` in a single symbolic execution pass.
Used by `Binder` to infer mismatched constants without brute-force probing. -/
def collectLeavesExec (it : InstrTree) (dt : DestTree) (isStored : Bool) :
    Nat → SymState → List (PathCond × Option SymVal × Option SymVal)
  | 0, _ => []
  | fuel + 1, st =>
    match it.lookup st.pc with
    | none => []
    | some ins =>
      match ins with
      | .jumpdest =>
        collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1 }
      | .push w val =>
        if st.stack.length < 1024 then
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1 + w, stack := .const val.toNat :: st.stack }
        else []
      | .callvalue =>
        if st.stack.length < 1024 then
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .callvalue :: st.stack }
        else []
      | .calldatasize =>
        if st.stack.length < 1024 then
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .cdSize :: st.stack }
        else []
      | .calldataload =>
        match st.stack with
        | .const off :: r =>
          if off == 0 then
            collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .cd0 :: r }
          else if off == 4 && !isStored then
            collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .affine 1 0 0 :: r }
          else []
        | _ => []
      | .shr =>
        match st.stack with
        | .const sh :: .cd0 :: r =>
          if sh == 224 then
            collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .sel :: r }
          else []
        | .const sh :: .const x :: r =>
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := .const (x >>> sh) :: r }
        | _ => []
      | .pop =>
        match st.stack with
        | _ :: r => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := r }
        | [] => []
      | .dup n =>
        if st.stack.length < 1024 then
          match st.stack[n - 1]? with
          | some a => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := a :: st.stack }
          | none => []
        else []
      | .swap n =>
        match st.stack, st.stack[n]? with
        | a :: r, some b =>
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := b :: r.set (n - 1) a }
        | _, _ => []
      | .add =>
        match st.stack with
        | a :: b :: r =>
          match symAdd st.cond a b with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .sub =>
        match st.stack with
        | a :: b :: r =>
          match symSub st.cond a b with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .mul =>
        match st.stack with
        | a :: b :: r =>
          match symMul st.cond a b with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .eq =>
        match st.stack with
        | a :: b :: r =>
          match symEq a b with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .iszero =>
        match st.stack with
        | a :: r =>
          match symIsZero a with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .gt =>
        match st.stack with
        | a :: b :: r =>
          match symGt st.cond a b with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .lt =>
        match st.stack with
        | a :: b :: r =>
          match symGt st.cond b a with
          | some res => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := res :: r }
          | none => []
        | _ => []
      | .mstore =>
        match st.stack with
        | .const 0 :: val :: r =>
          collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := r, mem0 := some val }
        | _ => []
      | .sload =>
        match st.stack with
        | .const 0 :: r =>
          if isStored then
            let v := st.slot0.getD (.affine 1 0 0)
            collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := v :: r }
          else []
        | _ => []
      | .sstore =>
        match st.stack with
        | .const 0 :: val :: r =>
          if isStored then
            collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := r, slot0 := some val }
          else []
        | _ => []
      | .jump =>
        match st.stack with
        | .const d :: r =>
          if dt.mem d then
            collectLeavesExec it dt isStored fuel { st with pc := d, stack := r }
          else []
        | _ => []
      | .jumpi =>
        match st.stack with
        | .const d :: c :: r =>
          if dt.mem d then
            match c with
            | .const 0 =>
              collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := r }
            | .const _ =>
              collectLeavesExec it dt isStored fuel { st with pc := d, stack := r }
            | _ =>
              match branchCond c with
              | none => []
              | some b =>
                let taken := match st.cond.assume b with
                  | none => []
                  | some cT => collectLeavesExec it dt isStored fuel { st with pc := d, stack := r, cond := cT }
                let fall := match st.cond.assume b.neg with
                  | none => []
                  | some cF => collectLeavesExec it dt isStored fuel { st with pc := st.pc + 1, stack := r, cond := cF }
                taken ++ fall
          else []
        | _ => []
      | .return_ =>
        match st.stack with
        | _ :: _ :: _ => [(st.cond, st.mem0, st.slot0)]
        | _ => []
      | _ => []

def collectReturnLeaves (code : List UInt8) (isStored : Bool) (fuel : Nat) :
    List (PathCond × Option SymVal × Option SymVal) :=
  let (it, dt) := buildTrees code
  collectLeavesExec it dt isStored fuel SymState.init

/-! ## Soundness proofs -/

private def expectedTx (goal : Goal) (sel : List UInt8) (f : Func) (call : Call) (σ : Storage) : Tx :=
  match goal with
  | .pure _ _ => Spec.pureTx σ (ofPureMir sel f call.value.toNat call.calldata)
  | .stored _ _ => Spec.effectToTx σ (ofStoredMir f call.value.toNat call.calldata (σ 0).toNat)

private def goalVar (goal : Goal) (call : Call) (σ : Storage) : Nat :=
  match goal with
  | .pure _ _ => (calldataload call.calldata 4).toNat
  | .stored _ _ => (σ 0).toNat

private def GoalMatches (goal : Goal) (sel : List UInt8) (f : Func) : Prop :=
  match goal with
  | .pure selNat s =>
    sel.length = 4 ∧ selNat = Spec.beNat sel ∧ analyze f = some s
  | .stored k maxIn =>
    f.ty = .u8 ∧ analyze f = some (.offset .u8 k maxIn)

private def StateMatches (st : SymState) (call : Call) (σ : Storage) (v : Nat) (s : Evm.State) : Prop :=
  st.cond.holds call v ∧
  s.pc = st.pc ∧
  (∀ sv, sv ∈ st.stack → sv.wf st.cond) ∧
  s.stack = st.stack.map (SymVal.eval call v) ∧
  (∀ sv, st.mem0 = some sv → sv.wf st.cond ∧ readMemory s.memory 0 32 = encodeWord (sv.eval call v).toNat) ∧
  (st.slot0 = none → s.storage = σ) ∧
  (∀ sv, st.slot0 = some sv → sv.wf st.cond ∧ s.storage = σ.set 0 (sv.eval call v)) ∧
  s.logs = []

private theorem matchAffine_sound {cond : PathCond} {sv : SymVal} {wScale wSub wAdd : Nat}
    {call : Call} {v : Nat} (hc : cond.holds call v)
    (hm : matchAffine cond sv wScale wSub wAdd = true) :
    wSub ≤ v ∧ (sv.eval call v).toNat = wScale * (v - wSub) + wAdd := by
  obtain ⟨_, _, _, _, _, hvlo, hvhi, _⟩ := hc
  cases sv with
  | affine sc sub ad =>
    simp only [matchAffine, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨hsub, hlt⟩, hcase⟩ := hm
    have h1 : sc * (v - sub) ≤ sc * (cond.varHi - sub) := Nat.mul_le_mul_left sc (by omega)
    have hto : (SymVal.eval call v (.affine sc sub ad)).toNat = sc * (v - sub) + ad := by
      simp only [SymVal.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sc * (v - sub) + ad < 2 ^ 256 by omega)]
    rcases hcase with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨hlo, hwsub⟩, heq⟩
    · exact ⟨by omega, hto⟩
    · have hveq : v = cond.varLo := by omega
      subst hveq
      exact ⟨hwsub, by rw [hto, heq]⟩
  | const c =>
    simp only [matchAffine, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hlt, hlo⟩, hwsub⟩, heq⟩ := hm
    have hveq : v = cond.varLo := by omega
    subst hveq
    refine ⟨hwsub, ?_⟩
    simp only [SymVal.eval, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, heq]
  | _ => simp [matchAffine] at hm

private theorem pure_sel_iff {cd sel : List UInt8} (hl : sel.length = 4) :
    ((calldataload cd 0 >>> 224).toNat = Spec.beNat sel) ↔ (List.range 4).map (byteAt cd) = sel := by
  have hiff := selector_eq_iff cd sel hl (BitVec.ofNat 256 (Spec.beNat sel)) rfl
  rw [← hiff]
  have hs : Spec.beNat sel < 2 ^ 256 := Nat.lt_trans (hl ▸ beNat_lt sel) (by decide)
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [Nat.mod_eq_of_lt hs] using h.symm
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hs] using this.symm

private theorem calldataload_getSel :
    (calldataload Spec.getSelector 0 >>> 224).toNat = getSelNat := by
  rw [selector_toNat]; rfl

private theorem calldataload_incSel :
    (calldataload Spec.incrementSelector 0 >>> 224).toNat = incSelNat := by
  rw [selector_toNat]; rfl

private theorem impliesRevert_sound {goal : Goal} {sel : List UInt8} {f : Func}
    {cond : PathCond} {call : Call} {σ : Storage}
    (hg : GoalMatches goal sel f)
    (hc : cond.holds call (goalVar goal call σ))
    (hr : goal.impliesRevert cond = true) :
    expectedTx goal sel f call σ = .revert [] := by
  obtain ⟨hvz, hseq, hsne, hleq, hlne, hvlo, hvhi, _⟩ := hc
  cases goal with
  | pure selNat s =>
    obtain ⟨hsel4, rfl, hana⟩ := hg
    simp only [expectedTx, ofPureMir, Spec.pureTx]
    simp only [Goal.impliesRevert, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · have hne : call.value.toNat ≠ 0 := by
        have hfalse := hvz false h1
        intro hz; simp [hz] at hfalse
      simp [hne]
    · have hmem : Spec.beNat sel ∈ cond.selNe := List.contains_iff_mem.mp h2
      have hne := hsne _ hmem
      have hdec : decodeArgWidth f.ty.bound sel call.calldata = none := by
        simp only [decodeArgWidth]
        split
        · rename_i hcd
          exfalso
          apply hne
          rw [pure_sel_iff hsel4, ← take_four call.calldata (by omega)]
          exact hcd.2
        · rfl
      by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hdec]
    · cases hse : cond.selEq with
      | none => simp [hse] at h3
      | some x =>
        rw [hse] at h3
        have hne : x ≠ Spec.beNat sel := bne_iff_ne.mp h3
        have hcur := hseq x hse
        have hdec : decodeArgWidth f.ty.bound sel call.calldata = none := by
          simp only [decodeArgWidth]
          split
          · rename_i hcd
            exfalso
            have heq : (calldataload call.calldata 0 >>> 224).toNat = Spec.beNat sel := by
              rw [pure_sel_iff hsel4, ← take_four call.calldata (by omega)]
              exact hcd.2
            omega
          · rfl
        by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hdec]
    · have hne : call.calldata.length ≠ 36 := hlne 36 (List.contains_iff_mem.mp h4)
      have hdec : decodeArgWidth f.ty.bound sel call.calldata = none := by simp [decodeArgWidth, hne]
      by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hdec]
    · cases hle : cond.lenEq with
      | none => simp [hle] at h5
      | some x =>
        rw [hle] at h5
        have hne : x ≠ 36 := bne_iff_ne.mp h5
        have hlen := hleq x hle
        have hdec : decodeArgWidth f.ty.bound sel call.calldata = none := by
          simp [decodeArgWidth, show call.calldata.length ≠ 36 by omega]
        by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hdec]
    · by_cases hv : call.value.toNat ≠ 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        cases hdec : decodeArgWidth f.ty.bound sel call.calldata with
        | none => rfl
        | some x =>
          simp only [decodeArgWidth] at hdec
          split at hdec
          · rename_i hcd
            split at hdec
            · rename_i hxlt
              cases hdec
              have hx : Spec.beNat (call.calldata.drop 4) = (calldataload call.calldata 4).toNat := by
                rw [calldataload_toNat, drop_four call.calldata hcd.1]
              have hev := analyze_sound f s hana (Spec.beNat (call.calldata.drop 4)) hxlt
              have hnot : ¬ (Spec.beNat (call.calldata.drop 4) ≤ s.maxInput) := by
                simp only [goalVar] at hvlo; omega
              dsimp only
              rw [hev]
              cases s with
              | offset _ _ _ => simp only [Summary.maxInput] at hnot; simp [Summary.eval, hnot]
              | piecewise _ _ _ _ => simp only [Summary.maxInput] at hnot; simp [Summary.eval, hnot]
            · cases hdec
          · cases hdec
  | stored k maxIn =>
    obtain ⟨hty, hana⟩ := hg
    simp only [expectedTx, ofStoredMir, Spec.effectToTx]
    simp only [Goal.impliesRevert, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    rcases hr with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · have hne : call.value.toNat ≠ 0 := by
        have hfalse := hvz false h1
        intro hz; simp [hz] at hfalse
      simp [hne]
    · have hne : call.calldata.length ≠ 4 := hlne 4 (List.contains_iff_mem.mp h2)
      have hng : call.calldata ≠ Spec.getSelector := fun he => hne (by simp [he, Spec.getSelector])
      have hni : call.calldata ≠ Spec.incrementSelector := fun he => hne (by simp [he, Spec.incrementSelector])
      by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hng, hni]
    · cases hle : cond.lenEq with
      | none => simp [hle] at h3
      | some x =>
        rw [hle] at h3
        have hne : x ≠ 4 := bne_iff_ne.mp h3
        have hlen := hleq x hle
        have hng : call.calldata ≠ Spec.getSelector := fun he => hne (by rw [← hlen, he]; rfl)
        have hni : call.calldata ≠ Spec.incrementSelector := fun he => hne (by rw [← hlen, he]; rfl)
        by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hng, hni]
    · obtain ⟨hnotG, hnotI⟩ := h4
      have hng : call.calldata ≠ Spec.getSelector := by
        intro he
        have hsel : (calldataload call.calldata 0 >>> 224).toNat = getSelNat := by
          rw [he]; exact calldataload_getSel
        rcases hnotG with hm | hse
        · exact hsne _ (List.contains_iff_mem.mp hm) hsel
        · cases hce : cond.selEq with
          | none => simp [hce] at hse
          | some x =>
            rw [hce] at hse
            have hne := bne_iff_ne.mp hse
            have hcur := hseq x hce
            omega
      have hni : call.calldata ≠ Spec.incrementSelector := by
        intro he
        have hsel : (calldataload call.calldata 0 >>> 224).toNat = incSelNat := by
          rw [he]; exact calldataload_incSel
        rcases hnotI with hm | hse
        · exact hsne _ (List.contains_iff_mem.mp hm) hsel
        · cases hce : cond.selEq with
          | none => simp [hce] at hse
          | some x =>
            rw [hce] at hse
            have hne := bne_iff_ne.mp hse
            have hcur := hseq x hce
            omega
      by_cases hv : call.value.toNat ≠ 0 <;> simp [hv, hng, hni]
    · obtain ⟨hse, hgt⟩ := h5
      have hcur := hseq getSelNat hse
      have hni : call.calldata ≠ Spec.incrementSelector := by
        intro he
        have h1 : (calldataload call.calldata 0 >>> 224).toNat = incSelNat := by rw [he]; exact calldataload_incSel
        rw [hcur] at h1; exact absurd h1 (by decide)
      have hbig0 : ¬ ((σ 0#256).toNat < 256) := by
        change ¬ ((σ 0).toNat < 256); simp only [goalVar] at hvlo; omega
      by_cases hv : call.value.toNat ≠ 0 <;> by_cases hg' : call.calldata = Spec.getSelector <;>
        simp [hv, hg', hni, hbig0]
    · obtain ⟨hse, hgt⟩ := h6
      have hcur := hseq incSelNat hse
      have hng : call.calldata ≠ Spec.getSelector := by
        intro he
        have h1 : (calldataload call.calldata 0 >>> 224).toNat = getSelNat := by rw [he]; exact calldataload_getSel
        rw [hcur] at h1; exact absurd h1 (by decide)
      by_cases hv : call.value.toNat ≠ 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, hng]
        by_cases hi' : call.calldata = Spec.incrementSelector
        · simp only [hi', ↓reduceIte]
          by_cases h256 : (σ 0).toNat < 256
          · have hlt : (σ 0).toNat < f.ty.bound := by rw [hty]; exact h256
            have hev := analyze_sound f (.offset .u8 k maxIn) hana (σ 0).toNat hlt
            have hnot : ¬ ((σ 0).toNat ≤ maxIn) := by simp only [goalVar] at hvlo; omega
            have hnone : eval f (σ 0).toNat = none := by
              rw [hev]; simp only [Summary.eval, hnot, ↓reduceIte]
            simp only [h256, ↓reduceIte, hnone]
          · simp only [h256, ↓reduceIte]
        · simp only [hi', ↓reduceIte]
    · have hbig0 : ¬ ((σ 0#256).toNat < 256) := by
        change ¬ ((σ 0).toNat < 256); simp only [goalVar] at hvlo; omega
      by_cases hv : call.value.toNat ≠ 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        by_cases hg' : call.calldata = Spec.getSelector
        · simp [hg', hbig0]
        · simp only [hg', ↓reduceIte]
          by_cases hi' : call.calldata = Spec.incrementSelector
          · simp [hi', hbig0]
          · simp [hi']

private theorem checkReturn_sound {goal : Goal} {sel : List UInt8} {f : Func}
    {st : SymState} {retOff retLen : SymVal} {call : Call} {σ : Storage} {s : Evm.State}
    (hg : GoalMatches goal sel f)
    (hm : StateMatches st call σ (goalVar goal call σ) s)
    (hret : goal.checkReturn st.cond st.mem0 st.slot0 retOff retLen = true) :
    let out := readMemory s.memory (retOff.eval call (goalVar goal call σ)).toNat
                                   (retLen.eval call (goalVar goal call σ)).toNat
    Tx.ok out s.storage s.logs = expectedTx goal sel f call σ := by
  rcases hm with ⟨hc, _, _, _, hmem0, hslotNone, hslotSome, hlogs⟩
  have ⟨hvz, hseq, _, hleq, _, hvlo, hvhi, _⟩ := hc
  cases goal with
  | pure selNat sum =>
    obtain ⟨hsel4, rfl, hana⟩ := hg
    have hwf := analyze_wf f sum hana
    simp only [Goal.checkReturn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hret
    obtain ⟨⟨⟨⟨⟨⟨⟨hslot, rfl⟩, rfl⟩, hvz0⟩, hse⟩, hle⟩, hhi⟩, hmatch⟩ := hret
    have hsn : st.slot0 = none := Option.isNone_iff_eq_none.mp hslot
    have hstor : s.storage = σ := hslotNone hsn
    have hv0 : call.value.toNat = 0 := beq_iff_eq.mp (hvz true hvz0)
    have hlen : call.calldata.length = 36 := hleq 36 hle
    have hselEq : (calldataload call.calldata 0 >>> 224).toNat = Spec.beNat sel := hseq _ hse
    have htake : call.calldata.take 4 = sel := by
      rw [take_four call.calldata (by omega)]
      exact (pure_sel_iff hsel4).mp hselEq
    have hx : (calldataload call.calldata 4).toNat = Spec.beNat (call.calldata.drop 4) := by
      rw [calldataload_toNat, drop_four call.calldata hlen]
    cases hme : st.mem0 with
    | none => simp [hme] at hmatch
    | some sv =>
      rw [hme] at hmatch
      have ⟨_, hread⟩ := hmem0 sv hme
      simp only [expectedTx, ofPureMir, Spec.pureTx, hv0, ne_eq, not_true_eq_false, ↓reduceIte,
        SymVal.eval, BitVec.toNat_ofNat]
      have hread' : readMemory s.memory 0 32 = encodeWord (sv.eval call (goalVar (.pure (Spec.beNat sel) sum) call σ)).toNat := hread
      simp only [hread', hstor, hlogs]
      simp only [goalVar, hx] at hvlo hvhi
      cases sum with
      | offset ty off maxIn =>
        obtain ⟨rfl, hmax, hoff⟩ := hwf
        simp only [Summary.maxInput] at hhi
        have hxlt : Spec.beNat (call.calldata.drop 4) < f.ty.bound :=
          (IntTy.le_maxVal_iff_lt_bound f.ty (Spec.beNat (call.calldata.drop 4))).mp (by omega)
        have hdec : decodeArgWidth f.ty.bound sel call.calldata = some (Spec.beNat (call.calldata.drop 4)) := by
          simp [decodeArgWidth, hlen, htake, hxlt]
        have hev := analyze_sound f (.offset f.ty off maxIn) hana (Spec.beNat (call.calldata.drop 4)) hxlt
        have hle_max : Spec.beNat (call.calldata.drop 4) ≤ maxIn := by omega
        simp only [matchPureSummary] at hmatch
        have ⟨_, hval⟩ := matchAffine_sound hc hmatch
        simp only [goalVar, Nat.one_mul, Nat.sub_zero] at hval
        simp only [hdec, hev, Summary.eval, hle_max, ↓reduceIte, goalVar]
        rw [hval, hx]
      | piecewise t a m maxIn =>
        obtain ⟨hty, ht0, ht65, ha65, hm0, hm65, htmax, hmax65⟩ := hwf
        simp only [Summary.maxInput] at hhi
        have hxlt : Spec.beNat (call.calldata.drop 4) < f.ty.bound := by
          rw [hty]; simp only [IntTy.bound]; omega
        have hdec : decodeArgWidth f.ty.bound sel call.calldata = some (Spec.beNat (call.calldata.drop 4)) := by
          simp [decodeArgWidth, hlen, htake, hxlt]
        have hev := analyze_sound f (.piecewise t a m maxIn) hana (Spec.beNat (call.calldata.drop 4)) hxlt
        have hle_max : Spec.beNat (call.calldata.drop 4) ≤ maxIn := by omega
        simp only [hdec, hev, Summary.eval, hle_max, ↓reduceIte, goalVar]
        simp only [matchPureSummary] at hmatch
        split at hmatch
        · rename_i hlt_t
          have ⟨_, hval⟩ := matchAffine_sound hc hmatch
          simp only [goalVar, Nat.one_mul, Nat.sub_zero] at hval
          have hxt : Spec.beNat (call.calldata.drop 4) < t := by omega
          simp only [hxt, ↓reduceIte]
          rw [hval, hx]
        · split at hmatch
          · rename_i hge_t
            have ⟨_, hval⟩ := matchAffine_sound hc hmatch
            simp only [goalVar, Nat.add_zero] at hval
            have hnot : ¬ (Spec.beNat (call.calldata.drop 4) < t) := by omega
            simp only [hnot, ↓reduceIte]
            rw [hval, Nat.mul_comm, hx]
          · cases hmatch
  | stored k maxIn =>
    obtain ⟨hty, hana⟩ := hg
    have hwf := analyze_wf f (.offset .u8 k maxIn) hana
    obtain ⟨_, hmax, hkmax⟩ := hwf
    simp only [IntTy.maxVal] at hmax hkmax
    simp only [Goal.checkReturn, Bool.and_eq_true, beq_iff_eq] at hret
    obtain ⟨⟨hvz0, hle⟩, hbranch⟩ := hret
    have hv0 : call.value.toNat = 0 := beq_iff_eq.mp (hvz true hvz0)
    have hlen : call.calldata.length = 4 := hleq 4 hle
    simp only [expectedTx, ofStoredMir, Spec.effectToTx, hv0, ne_eq, not_true_eq_false, ↓reduceIte]
    split at hbranch
    · rename_i hget
      have hselEq := hseq getSelNat hget
      have hcd : call.calldata = Spec.getSelector :=
        eq_of_selector call.calldata Spec.getSelector hlen ((pure_sel_iff rfl).mp hselEq)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbranch
      obtain ⟨⟨⟨⟨hslot, rfl⟩, rfl⟩, hhi⟩, hmatch⟩ := hbranch
      have hsn : st.slot0 = none := Option.isNone_iff_eq_none.mp hslot
      have hstor : s.storage = σ := hslotNone hsn
      have h256 : (σ 0).toNat < 256 := by simp only [goalVar] at hvhi; omega
      cases hme : st.mem0 with
      | none => simp [hme] at hmatch
      | some sv =>
        rw [hme] at hmatch
        have ⟨_, hread⟩ := hmem0 sv hme
        have ⟨_, hval⟩ := matchAffine_sound hc hmatch
        simp only [goalVar, Nat.one_mul, Nat.sub_zero, Nat.add_zero] at hval
        simp only [SymVal.eval, BitVec.toNat_ofNat, hcd, h256, ↓reduceIte, hstor, hlogs]
        rw [hread]
        simp only [goalVar, hval]
    · split at hbranch
      · rename_i hnotget hinc
        have hselEq := hseq incSelNat hinc
        have hcd : call.calldata = Spec.incrementSelector :=
          eq_of_selector call.calldata Spec.incrementSelector hlen ((pure_sel_iff rfl).mp hselEq)
        have hne : Spec.incrementSelector ≠ Spec.getSelector := by decide
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbranch
        obtain ⟨⟨⟨rfl, rfl⟩, hhi⟩, hmatch⟩ := hbranch
        have h256 : (σ 0).toNat < 256 := by simp only [goalVar] at hvhi; omega
        have hlt : (σ 0).toNat < f.ty.bound := by rw [hty]; exact h256
        have hev := analyze_sound f (.offset .u8 k maxIn) hana (σ 0).toNat hlt
        have hle_max : (σ 0).toNat ≤ maxIn := by simp only [goalVar] at hvhi; omega
        have hsum256 : (σ 0).toNat + k < 256 := by omega
        cases hsl : st.slot0 with
        | none => simp [hsl] at hmatch
        | some sv =>
          rw [hsl] at hmatch
          have ⟨_, hstor⟩ := hslotSome sv hsl
          have ⟨_, hval⟩ := matchAffine_sound hc hmatch
          have hword : sv.eval call (σ 0).toNat = BitVec.ofNat 256 ((σ 0).toNat + k) := by
            apply BitVec.eq_of_toNat_eq
            simp only [goalVar, Nat.one_mul, Nat.sub_zero] at hval
            have hlt256 : (σ 0).toNat + k < 2 ^ 256 := Nat.lt_trans hsum256 (by decide)
            rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
          have hev' : eval f (σ 0).toNat = some ((σ 0).toNat + k) := by
            rw [hev]; simp only [Summary.eval, hle_max, ↓reduceIte]
          have hread0 : readMemory s.memory (SymVal.eval call (goalVar (.stored k maxIn) call σ) (.const 0)).toNat
              (SymVal.eval call (goalVar (.stored k maxIn) call σ) (.const 0)).toNat = [] := rfl
          rw [hread0, hstor, hlogs]
          simp only [hcd, hne, ↓reduceIte, h256, hev', hsum256, goalVar]
          rw [hword]
      · cases hbranch

private theorem branchCond_sound {c : SymVal} {b : SymBool} {cond : PathCond}
    {call : Call} {v : Nat} (hvalid : call.Valid) (hwf : c.wf cond)
    (h : branchCond c = some b) :
    (c.eval call v ≠ 0#256) ↔ b.evalBool call v = true := by
  cases c <;> simp only [branchCond] at h <;> cases h
  · simp only [SymVal.eval, SymBool.evalBool, bne_iff_ne, ne_eq]
    constructor
    · intro hne hz; exact hne (BitVec.eq_of_toNat_eq (by simpa using hz))
    · intro hne hz; exact hne (by simpa using congrArg BitVec.toNat hz)
  · rename_i n
    simp only [SymVal.eval, SymBool.evalBool, bne_iff_ne, ne_eq]
    have hiff := sub_eq_zero_iff_eq hvalid hwf
    constructor
    · intro hne heq; exact hne (hiff.mpr heq)
    · intro hne heq; exact hne (hiff.mp heq)
  · simp only [SymVal.eval]
    by_cases hbv : b.evalBool call v = true <;> simp [hbv]

private theorem Storage.set_set_same (σ : Storage) (k v1 v2 : Word) :
    (σ.set k v1).set k v2 = σ.set k v2 := by
  funext j
  by_cases h : j = k <;> simp [Storage.set, h]

private theorem StateMatches.weakenCond {st : SymState} {c' : PathCond}
    {call : Call} {σ : Storage} {v : Nat} {s : Evm.State}
    (hm : StateMatches st call σ v s) (hc' : c'.holds call v)
    (hlo : st.cond.varLo ≤ c'.varLo) (hhi : c'.varHi ≤ st.cond.varHi) :
    StateMatches { st with cond := c' } call σ v s := by
  obtain ⟨_, hpc, hswf, hst, hmem, hsln, hsls, hlogs⟩ := hm
  refine ⟨hc', hpc, fun sv hmem' => SymVal.wf_mono (hswf sv hmem') hlo hhi, hst,
    fun sv h => let ⟨hw, hr⟩ := hmem sv h; ⟨SymVal.wf_mono hw hlo hhi, hr⟩,
    hsln, fun sv h => let ⟨hw, hs⟩ := hsls sv h; ⟨SymVal.wf_mono hw hlo hhi, hs⟩, hlogs⟩

private theorem symExec_sound {code sel : List UInt8} {it : InstrTree} {dt : DestTree}
    {goal : Goal} {f : Func}
    (hdecTree : ∀ pc ins, it.lookup pc = some ins → decode code pc = ins)
    (hdestTree : ∀ pc, dt.mem pc = true → pc ∈ jumpdests code)
    (hg : GoalMatches goal sel f) :
    ∀ (fuel : Nat) (st : SymState) (call : Call) (σ : Storage) (s : Evm.State),
      call.Valid →
      StateMatches st call σ (goalVar goal call σ) s →
      symExec it dt goal fuel st = true →
      let fr := runFrom code (jumpdests code) call fuel s
      (match fr.halt with
       | .ret d => Tx.ok d fr.storage fr.logs
       | .revert d => Tx.revert d
       | h => Tx.failed h) = expectedTx goal sel f call σ
  | 0, _, _, _, _, _, _, h => by simp [symExec] at h
  | fuel + 1, st, call, σ, s, hvalid, hm, h => by
    simp only [symExec] at h
    cases hlk : it.lookup st.pc with
    | none => simp [hlk] at h
    | some ins =>
      rw [hlk] at h
      have hdec : decode code s.pc = ins := by
        rw [hm.2.1]; exact hdecTree st.pc ins hlk
      have hrun : runFrom code (jumpdests code) call (fuel + 1) s =
          match exec code (jumpdests code) call s ins with
          | .inl s' => runFrom code (jumpdests code) call fuel s'
          | .inr hlt => ⟨hlt, s.storage, s.logs⟩ := by
        show (match step code (jumpdests code) call s with
          | .inl s' => runFrom code (jumpdests code) call fuel s'
          | .inr hlt => ⟨hlt, s.storage, s.logs⟩) = _
        unfold step; rw [hdec]
      rw [hrun]
      obtain ⟨hc, hpc, hswf, hstk, hmem0, hsln, hsls, hlogs⟩ := hm
      have hbin : ∀ (fn : Word → Word → Word) (symOp : SymVal → SymVal → Option SymVal),
          (∀ a b res, a.wf st.cond → b.wf st.cond → symOp a b = some res →
            res.wf st.cond ∧ res.eval call (goalVar goal call σ) =
              fn (a.eval call (goalVar goal call σ)) (b.eval call (goalVar goal call σ))) →
          (match st.stack with
           | a :: b :: r => match symOp a b with
             | some res => symExec it dt goal fuel { st with pc := st.pc + 1, stack := res :: r }
             | none => false
           | _ => false) = true →
          (let fr := match exec.binary s fn with
            | .inl s' => runFrom code (jumpdests code) call fuel s'
            | .inr hlt => ⟨hlt, s.storage, s.logs⟩
           match fr.halt with
           | .ret d => Tx.ok d fr.storage fr.logs
           | .revert d => Tx.revert d
           | h => Tx.failed h) = expectedTx goal sel f call σ := by
        intro fn symOp hsound hstep
        cases hst0 : st.stack with
        | nil => simp [hst0] at hstep
        | cons a rest =>
          cases rest with
          | nil => simp [hst0] at hstep
          | cons b r =>
            rw [hst0] at hstep hstk hswf
            dsimp only at hstep
            cases hop : symOp a b with
            | none => simp [hop] at hstep
            | some res =>
              rw [hop] at hstep
              have ⟨hwfr, hevr⟩ := hsound a b res (hswf a (List.mem_cons_self ..))
                (hswf b (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hop
              have hwf' : ∀ sv, sv ∈ res :: r → sv.wf st.cond := by
                intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
                · exact hwfr
                · exact hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
              simp only [exec.binary, hstk, List.map_cons]
              rw [← hevr]
              exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := res :: r }
                call σ { s with pc := s.pc + 1, stack := res.eval call (goalVar goal call σ) :: r.map (SymVal.eval call _) }
                hvalid ⟨hc, by simp [hpc], hwf', rfl, hmem0, hsln, hsls, hlogs⟩ hstep
      cases ins with
      | jumpdest =>
        dsimp only at h
        simp only [exec]
        exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1 } call σ
          { s with pc := s.pc + 1 } hvalid
          ⟨hc, by simp [hpc], hswf, hstk, hmem0, hsln, hsls, hlogs⟩ h
      | push w val =>
        dsimp only at h
        split at h
        · rename_i hlen
          have hslen : s.stack.length < 1024 := by simp [hstk, hlen]
          simp only [exec, hslen, ↓reduceIte]
          have hwf' : ∀ sv, sv ∈ SymVal.const val.toNat :: st.stack → sv.wf st.cond := by
            intro sv hm'
            rcases List.mem_cons.mp hm' with rfl | ht
            · exact val.isLt
            · exact hswf sv ht
          have hstk' : val :: s.stack = (SymVal.const val.toNat :: st.stack).map (SymVal.eval call (goalVar goal call σ)) := by
            have hv : BitVec.ofNat 256 val.toNat = val :=
              BitVec.eq_of_toNat_eq (by simp)
            simp [hstk, SymVal.eval, hv]
          exact symExec_sound hdecTree hdestTree hg fuel
            { st with pc := st.pc + 1 + w, stack := .const val.toNat :: st.stack }
            call σ { s with pc := s.pc + 1 + w, stack := val :: s.stack } hvalid
            ⟨hc, by simp [hpc], hwf', hstk', hmem0, hsln, hsls, hlogs⟩ h
        · cases h
      | callvalue =>
        dsimp only at h
        split at h
        · rename_i hlen
          have hslen : s.stack.length < 1024 := by simp [hstk, hlen]
          simp only [exec, exec.pushed, hslen, ↓reduceIte]
          have hwf' : ∀ sv, sv ∈ SymVal.callvalue :: st.stack → sv.wf st.cond := by
            intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
            · trivial
            · exact hswf sv ht
          exact symExec_sound hdecTree hdestTree hg fuel
            { st with pc := st.pc + 1, stack := .callvalue :: st.stack }
            call σ { s with pc := s.pc + 1, stack := call.value :: s.stack } hvalid
            ⟨hc, by simp [hpc], hwf', by simp [hstk, SymVal.eval], hmem0, hsln, hsls, hlogs⟩ h
        · cases h
      | calldatasize =>
        dsimp only at h
        split at h
        · rename_i hlen
          have hslen : s.stack.length < 1024 := by simp [hstk, hlen]
          simp only [exec, exec.pushed, hslen, ↓reduceIte]
          have hwf' : ∀ sv, sv ∈ SymVal.cdSize :: st.stack → sv.wf st.cond := by
            intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
            · trivial
            · exact hswf sv ht
          exact symExec_sound hdecTree hdestTree hg fuel
            { st with pc := st.pc + 1, stack := .cdSize :: st.stack }
            call σ { s with pc := s.pc + 1, stack := BitVec.ofNat 256 call.calldata.length :: s.stack } hvalid
            ⟨hc, by simp [hpc], hwf', by simp [hstk, SymVal.eval], hmem0, hsln, hsls, hlogs⟩ h
        · cases h
      | calldataload =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons top r =>
          rw [hst0] at h hstk hswf
          cases top with
          | const off =>
            by_cases h0 : off = 0
            · subst h0
              simp only [beq_self_eq_true, ↓reduceIte] at h
              simp only [hstk, List.map_cons, SymVal.eval, exec, BitVec.toNat_ofNat]
              have hwf' : ∀ sv, sv ∈ SymVal.cd0 :: r → sv.wf st.cond := by
                intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
                · trivial
                · exact hswf sv (List.mem_cons_of_mem _ ht)
              exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := .cd0 :: r }
                call σ { s with pc := s.pc + 1, stack := calldataload call.calldata 0 :: r.map (SymVal.eval call _) }
                hvalid ⟨hc, by simp [hpc], hwf', by simp [SymVal.eval], hmem0, hsln, hsls, hlogs⟩ h
            · have h0f : (off == 0) = false := beq_false_of_ne h0
              simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h4 : off = 4
              · subst h4
                simp only [beq_self_eq_true, Bool.true_and] at h
                split at h
                · rename_i hnotst
                  cases goal with
                  | stored _ _ => simp [Goal.isStored] at hnotst
                  | pure selNat sum =>
                    simp only [hstk, List.map_cons, SymVal.eval, exec, BitVec.toNat_ofNat]
                    have hwf' : ∀ sv, sv ∈ SymVal.affine 1 0 0 :: r → sv.wf st.cond := by
                      intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
                      · exact ⟨Nat.zero_le _, by simp only [Nat.one_mul, Nat.sub_zero, Nat.add_zero]; exact hc.2.2.2.2.2.2.2⟩
                      · exact hswf sv (List.mem_cons_of_mem _ ht)
                    have hev : calldataload call.calldata 4 =
                        SymVal.eval call (goalVar (.pure selNat sum) call σ) (.affine 1 0 0) := by
                      apply BitVec.eq_of_toNat_eq
                      simp [SymVal.eval, goalVar]
                    exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := .affine 1 0 0 :: r }
                      call σ { s with pc := s.pc + 1, stack := calldataload call.calldata 4 :: r.map (SymVal.eval call _) }
                      hvalid ⟨hc, by simp [hpc], hwf', by simp [hev], hmem0, hsln, hsls, hlogs⟩ h
                · cases h
              · have h4f : (off == 4) = false := beq_false_of_ne h4
                simp [h4f] at h
          | _ => simp at h
      | shr =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons a rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons b r =>
            rw [hst0] at h hstk hswf
            cases a with
            | const sh =>
              cases b with
              | cd0 =>
                by_cases h224 : sh = 224
                · subst h224
                  simp only [beq_self_eq_true, ↓reduceIte] at h
                  simp only [hstk, List.map_cons, SymVal.eval, exec, exec.binary, BitVec.toNat_ofNat]
                  have hwf' : ∀ sv, sv ∈ SymVal.sel :: r → sv.wf st.cond := by
                    intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
                    · trivial
                    · exact hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
                  exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := .sel :: r }
                    call σ { s with pc := s.pc + 1, stack := (calldataload call.calldata 0 >>> 224) :: r.map (SymVal.eval call _) }
                    hvalid ⟨hc, by simp [hpc], hwf', by simp [SymVal.eval], hmem0, hsln, hsls, hlogs⟩ h
                · have h224f : (sh == 224) = false := beq_false_of_ne h224
                  simp [h224f] at h
              | const x =>
                have hsh : sh < 2 ^ 256 := hswf (.const sh) (List.mem_cons_self ..)
                have hx : x < 2 ^ 256 := hswf (.const x) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hshr : (BitVec.ofNat 256 x >>> (BitVec.ofNat 256 sh).toNat) = BitVec.ofNat 256 (x >>> sh) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh, Nat.mod_eq_of_lt hx]
                  have hlt : x >>> sh < 2 ^ 256 := by
                    rw [Nat.shiftRight_eq_div_pow]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_self x _) hx
                  rw [Nat.mod_eq_of_lt hlt]
                have hwf' : ∀ sv, sv ∈ SymVal.const (x >>> sh) :: r → sv.wf st.cond := by
                  intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
                  · rw [SymVal.wf, Nat.shiftRight_eq_div_pow]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_self x _) hx
                  · exact hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
                simp only [hstk, List.map_cons, SymVal.eval, exec, exec.binary, hshr]
                exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := .const (x >>> sh) :: r }
                  call σ { s with pc := s.pc + 1, stack := BitVec.ofNat 256 (x >>> sh) :: r.map (SymVal.eval call _) }
                  hvalid ⟨hc, by simp [hpc], hwf', by simp [SymVal.eval], hmem0, hsln, hsls, hlogs⟩ h
              | _ => simp at h
            | _ => simp at h
      | pop =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons _ r =>
          rw [hst0] at h hstk hswf
          dsimp only at h
          simp only [hstk, List.map_cons, exec]
          exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := r }
            call σ { s with pc := s.pc + 1, stack := r.map (SymVal.eval call _) }
            hvalid ⟨hc, by simp [hpc], fun sv hm' => hswf sv (List.mem_cons_of_mem _ hm'), rfl, hmem0, hsln, hsls, hlogs⟩ h
      | dup n =>
        dsimp only at h
        split at h
        · rename_i hlen
          cases hget : st.stack[n - 1]? with
          | none => simp [hget] at h
          | some a =>
            rw [hget] at h
            dsimp only at h
            have hslen : s.stack.length < 1024 := by simp [hstk, hlen]
            have hsget : s.stack[n - 1]? = some (a.eval call (goalVar goal call σ)) := by
              rw [hstk, List.getElem?_map, hget]; rfl
            simp only [exec, hsget, exec.pushed, hslen, ↓reduceIte]
            have hwf' : ∀ sv, sv ∈ a :: st.stack → sv.wf st.cond := by
              intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
              · exact hswf sv (List.mem_of_getElem? hget)
              · exact hswf sv ht
            exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := a :: st.stack }
              call σ { s with pc := s.pc + 1, stack := a.eval call (goalVar goal call σ) :: s.stack }
              hvalid ⟨hc, by simp [hpc], hwf', by simp [hstk], hmem0, hsln, hsls, hlogs⟩ h
        · cases h
      | swap n =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons a r =>
          rw [hst0] at h hstk hswf
          cases hget : (a :: r)[n]? with
          | none => simp [hget] at h
          | some b =>
            rw [hget] at h
            have hwf' : ∀ sv, sv ∈ b :: r.set (n - 1) a → sv.wf st.cond := by
              intro sv hm'
              rcases List.mem_cons.mp hm' with rfl | ht
              · exact hswf sv (List.mem_of_getElem? hget)
              · rcases List.mem_or_eq_of_mem_set ht with hr | rfl
                · exact hswf sv (List.mem_cons_of_mem _ hr)
                · exact hswf sv (List.mem_cons_self ..)
            have hstk' : b.eval call (goalVar goal call σ) :: (r.map (SymVal.eval call (goalVar goal call σ))).set (n - 1) (a.eval call (goalVar goal call σ)) =
                (b :: r.set (n - 1) a).map (SymVal.eval call (goalVar goal call σ)) := by
              simp [List.map_set]
            have hgetM : ((a :: r).map (SymVal.eval call (goalVar goal call σ)))[n]? =
                some (b.eval call (goalVar goal call σ)) := by
              rw [List.getElem?_map, hget]; rfl
            simp only [exec, hstk]
            rw [hgetM]
            simp only [List.map_cons]
            exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := b :: r.set (n - 1) a }
              call σ { s with pc := s.pc + 1, stack := b.eval call (goalVar goal call σ) :: (r.map (SymVal.eval call (goalVar goal call σ))).set (n - 1) (a.eval call (goalVar goal call σ)) }
              hvalid ⟨hc, by simp [hpc], hwf', hstk', hmem0, hsln, hsls, hlogs⟩ h
      | add =>
        exact hbin (· + ·) (symAdd st.cond) (fun _ _ _ ha hb hop => symAdd_sound hc ha hb hop) h
      | sub =>
        exact hbin (· - ·) (symSub st.cond) (fun _ _ _ ha hb hop => symSub_sound hc ha hb hop) h
      | mul =>
        exact hbin (· * ·) (symMul st.cond) (fun _ _ _ ha hb hop => symMul_sound hc ha hb hop) h
      | eq =>
        exact hbin (fun a b => if a = b then 1 else 0) symEq
          (fun _ _ _ ha hb hop => symEq_sound hvalid ha hb hop) h
      | iszero =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons a r =>
          rw [hst0] at h hstk hswf
          dsimp only at h
          cases hop : symIsZero a with
          | none => simp [hop] at h
          | some res =>
            rw [hop] at h
            have ⟨hwfr, hevr⟩ := symIsZero_sound (v := goalVar goal call σ) hvalid (hswf a (List.mem_cons_self ..)) hop
            have hevr' : (if SymVal.eval call (goalVar goal call σ) a = (0 : Word)
                then (1 : Word) else (0 : Word)) = SymVal.eval call (goalVar goal call σ) res := hevr.symm
            simp only [hstk, List.map_cons, exec, hevr']
            have hwf' : ∀ sv, sv ∈ res :: r → sv.wf st.cond := by
              intro sv hm'; rcases List.mem_cons.mp hm' with rfl | ht
              · exact hwfr
              · exact hswf sv (List.mem_cons_of_mem _ ht)
            exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := res :: r }
              call σ { s with pc := s.pc + 1, stack := res.eval call (goalVar goal call σ) :: r.map (SymVal.eval call _) }
              hvalid ⟨hc, by simp [hpc], hwf', rfl, hmem0, hsln, hsls, hlogs⟩ h
      | gt =>
        exact hbin (fun a b => if b < a then 1 else 0) (symGt st.cond)
          (fun _ _ _ ha hb hop => symGt_sound hc ha hb hop) h
      | lt =>
        exact hbin (fun a b => if a < b then 1 else 0) (fun a b => symGt st.cond b a)
          (fun _ _ _ ha hb hop => symGt_sound hc hb ha hop) h
      | mstore =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons off rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons val r =>
            rw [hst0] at h hstk hswf
            cases off with
            | const k =>
              cases k with
              | zero =>
                simp only [hstk, List.map_cons, SymVal.eval, exec, BitVec.toNat_ofNat]
                have hmem' : ∀ sv, some val = some sv →
                    sv.wf st.cond ∧ readMemory (mstore s.memory 0 (val.eval call (goalVar goal call σ))) 0 32 =
                      encodeWord (sv.eval call (goalVar goal call σ)).toNat := by
                  intro sv heq; cases heq
                  exact ⟨hswf val (List.mem_cons_of_mem _ (List.mem_cons_self ..)), return_word _ _⟩
                exact symExec_sound hdecTree hdestTree hg fuel
                  { st with pc := st.pc + 1, stack := r, mem0 := some val } call σ
                  { s with pc := s.pc + 1, stack := r.map (SymVal.eval call _),
                           memory := mstore s.memory 0 (val.eval call (goalVar goal call σ)) }
                  hvalid ⟨hc, by simp [hpc], fun sv hm' => hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')),
                    rfl, hmem', hsln, hsls, hlogs⟩ h
              | succ _ => simp at h
            | _ => simp at h
      | sload =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons key r =>
          rw [hst0] at h hstk hswf
          cases key with
          | const k =>
            cases k with
            | zero =>
              cases goal with
              | pure _ _ => simp [Goal.isStored] at h
              | stored off maxIn =>
                simp only [Goal.isStored, ↓reduceIte] at h
                simp only [hstk, List.map_cons, SymVal.eval, exec]
                let sv := st.slot0.getD (.affine 1 0 0)
                have ⟨hwfsv, hevsv⟩ : sv.wf st.cond ∧ s.storage 0#256 = sv.eval call (σ 0).toNat := by
                  cases hsl : st.slot0 with
                  | none =>
                    have hst_eq := hsln hsl
                    refine ⟨?_, ?_⟩
                    · simp only [sv, hsl, Option.getD_none, SymVal.wf, Nat.one_mul, Nat.sub_zero, Nat.add_zero]
                      exact ⟨Nat.zero_le _, hc.2.2.2.2.2.2.2⟩
                    · apply BitVec.eq_of_toNat_eq
                      simp [sv, hsl, hst_eq, SymVal.eval]
                  | some w =>
                    have ⟨hw, hs⟩ := hsls w hsl
                    refine ⟨by simp [sv, hsl]; exact hw, ?_⟩
                    simp only [sv, hsl, Option.getD_some, hs, goalVar]
                    exact Storage.set_eq σ 0 _
                have hwf' : ∀ x, x ∈ sv :: r → x.wf st.cond := by
                  intro x hm'; rcases List.mem_cons.mp hm' with rfl | ht
                  · exact hwfsv
                  · exact hswf x (List.mem_cons_of_mem _ ht)
                exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := sv :: r }
                  call σ { s with pc := s.pc + 1, stack := s.storage 0#256 :: r.map (SymVal.eval call _) }
                  hvalid ⟨hc, by simp [hpc], hwf', by simp [goalVar, hevsv], hmem0, hsln, hsls, hlogs⟩ h
            | succ _ => simp at h
          | _ => simp at h
      | sstore =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons key rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons val r =>
            rw [hst0] at h hstk hswf
            cases key with
            | const k =>
              cases k with
              | zero =>
                cases goal with
                | pure _ _ => simp [Goal.isStored] at h
                | stored off maxIn =>
                  simp only [Goal.isStored, ↓reduceIte] at h
                  simp only [hstk, List.map_cons, SymVal.eval, exec]
                  have hstor' : s.storage.set 0#256 (val.eval call (goalVar (.stored off maxIn) call σ)) =
                      σ.set 0 (val.eval call (goalVar (.stored off maxIn) call σ)) := by
                    cases hsl : st.slot0 with
                    | none => rw [hsln hsl]; rfl
                    | some w => rw [(hsls w hsl).2]; exact Storage.set_set_same σ 0 _ _
                  have hsls' : ∀ sv, some val = some sv →
                      sv.wf st.cond ∧ s.storage.set 0#256 (val.eval call (goalVar (.stored off maxIn) call σ)) =
                        σ.set 0 (sv.eval call (goalVar (.stored off maxIn) call σ)) := by
                    intro sv heq; cases heq
                    exact ⟨hswf val (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hstor'⟩
                  exact symExec_sound hdecTree hdestTree hg fuel
                    { st with pc := st.pc + 1, stack := r, slot0 := some val } call σ
                    { s with pc := s.pc + 1, stack := r.map (SymVal.eval call _),
                             storage := s.storage.set 0#256 (val.eval call (goalVar (.stored off maxIn) call σ)) }
                    hvalid ⟨hc, by simp [hpc], fun sv hm' => hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')),
                      rfl, hmem0, (fun h' => nomatch h'), hsls', hlogs⟩ h
              | succ _ => simp at h
            | _ => simp at h
      | jump =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons dest r =>
          rw [hst0] at h hstk hswf
          cases dest with
          | const d =>
            dsimp only at h
            split at h
            · rename_i hdest
              have hd256 : d < 2 ^ 256 := hswf (.const d) (List.mem_cons_self ..)
              have hmemd : d ∈ jumpdests code := hdestTree d hdest
              simp only [hstk, List.map_cons, SymVal.eval, exec, exec.jumpTo, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hd256, hmemd, ↓reduceIte]
              exact symExec_sound hdecTree hdestTree hg fuel { st with pc := d, stack := r }
                call σ { s with pc := d, stack := r.map (SymVal.eval call _) }
                hvalid ⟨hc, rfl, fun sv hm' => hswf sv (List.mem_cons_of_mem _ hm'),
                  rfl, hmem0, hsln, hsls, hlogs⟩ h
            · cases h
          | _ => simp at h
      | jumpi =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons dest rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons c r =>
            rw [hst0] at h hstk hswf
            cases dest with
            | const d =>
              dsimp only at h
              split at h
              · rename_i hdest
                have hd256 : d < 2 ^ 256 := hswf (.const d) (List.mem_cons_self ..)
                have hcwf : c.wf st.cond := hswf c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hrwf : ∀ sv, sv ∈ r → sv.wf st.cond :=
                  fun sv hm' => hswf sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
                have hmemd : d ∈ jumpdests code := hdestTree d hdest
                simp only [hstk, List.map_cons, exec, exec.jumpTo]
                have hd_eval : (SymVal.eval call (goalVar goal call σ) (.const d)).toNat = d := by
                  simp [SymVal.eval, Nat.mod_eq_of_lt hd256]
                have hbranchCase : ∀ (b : SymBool),
                    branchCond c = some b →
                    ((match st.cond.assume b with
                      | none => true
                      | some cT => symExec it dt goal fuel { st with pc := d, stack := r, cond := cT }) &&
                     (match st.cond.assume b.neg with
                      | none => true
                      | some cF => symExec it dt goal fuel { st with pc := st.pc + 1, stack := r, cond := cF })) = true →
                    (let fr := match (if c.eval call (goalVar goal call σ) = 0#256 then
                        Sum.inl { s with pc := s.pc + 1, stack := r.map (SymVal.eval call (goalVar goal call σ)) }
                      else if (SymVal.eval call (goalVar goal call σ) (.const d)).toNat ∈ jumpdests code then
                        Sum.inl { s with pc := (SymVal.eval call (goalVar goal call σ) (.const d)).toNat,
                                         stack := r.map (SymVal.eval call (goalVar goal call σ)) }
                      else Sum.inr (.invalid (.badJump (SymVal.eval call (goalVar goal call σ) (.const d)).toNat))) with
                      | .inl s' => runFrom code (jumpdests code) call fuel s'
                      | .inr hlt => ⟨hlt, s.storage, s.logs⟩
                     match fr.halt with
                     | .ret d => Tx.ok d fr.storage fr.logs
                     | .revert d => Tx.revert d
                     | h => Tx.failed h) = expectedTx goal sel f call σ := by
                  intro b hbc hboth
                  simp only [Bool.and_eq_true] at hboth
                  obtain ⟨htaken, hfall⟩ := hboth
                  have hiff := branchCond_sound (v := goalVar goal call σ) hvalid hcwf hbc
                  by_cases hcz : c.eval call (goalVar goal call σ) = 0#256
                  · rw [if_pos hcz]
                    have hbf : b.evalBool call (goalVar goal call σ) = false := by
                      cases hbv : b.evalBool call (goalVar goal call σ)
                      · rfl
                      · exact absurd hcz (hiff.mpr hbv)
                    have hneg : b.neg.evalBool call (goalVar goal call σ) = true := by
                      rw [SymBool.evalBool_neg, hbf]; rfl
                    obtain ⟨cF, hAF, hcF⟩ := PathCond.assume_sound hc hneg
                    rw [hAF] at hfall
                    have ⟨hlo, hhi⟩ := PathCond.assume_bounds hAF
                    have hm' := StateMatches.weakenCond
                      (st := { st with pc := st.pc + 1, stack := r })
                      (s := { s with pc := s.pc + 1, stack := r.map (SymVal.eval call (goalVar goal call σ)) })
                      ⟨hc, by simp [hpc], hrwf, rfl, hmem0, hsln, hsls, hlogs⟩ hcF hlo hhi
                    exact symExec_sound hdecTree hdestTree hg fuel
                      { st with pc := st.pc + 1, stack := r, cond := cF } call σ
                      { s with pc := s.pc + 1, stack := r.map (SymVal.eval call _) }
                      hvalid hm' hfall
                  · rw [if_neg hcz, hd_eval, if_pos hmemd]
                    have hbt : b.evalBool call (goalVar goal call σ) = true := hiff.mp hcz
                    obtain ⟨cT, hAT, hcT⟩ := PathCond.assume_sound hc hbt
                    rw [hAT] at htaken
                    have ⟨hlo, hhi⟩ := PathCond.assume_bounds hAT
                    have hm' := StateMatches.weakenCond
                      (st := { st with pc := d, stack := r })
                      (s := { s with pc := d, stack := r.map (SymVal.eval call (goalVar goal call σ)) })
                      ⟨hc, rfl, hrwf, rfl, hmem0, hsln, hsls, hlogs⟩ hcT hlo hhi
                    exact symExec_sound hdecTree hdestTree hg fuel
                      { st with pc := d, stack := r, cond := cT } call σ
                      { s with pc := d, stack := r.map (SymVal.eval call _) }
                      hvalid hm' htaken
                cases c with
                | const cn =>
                  cases cn with
                  | zero =>
                    simp only [SymVal.eval]
                    exact symExec_sound hdecTree hdestTree hg fuel { st with pc := st.pc + 1, stack := r }
                      call σ { s with pc := s.pc + 1, stack := r.map (SymVal.eval call _) }
                      hvalid ⟨hc, by simp [hpc], hrwf, rfl, hmem0, hsln, hsls, hlogs⟩ h
                  | succ cn' =>
                    have hne : ¬ (SymVal.eval call (goalVar goal call σ) (.const (cn' + 1)) = (0 : Word)) := by
                      intro hz
                      have h1 := congrArg BitVec.toNat hz
                      simp only [SymVal.eval, BitVec.toNat_ofNat] at h1
                      have hlt : cn' + 1 < 2 ^ 256 := hcwf
                      rw [Nat.mod_eq_of_lt hlt] at h1
                      exact Nat.succ_ne_zero cn' h1
                    rw [if_neg hne, hd_eval, if_pos hmemd]
                    exact symExec_sound hdecTree hdestTree hg fuel { st with pc := d, stack := r }
                      call σ { s with pc := d, stack := r.map (SymVal.eval call _) }
                      hvalid ⟨hc, rfl, hrwf, rfl, hmem0, hsln, hsls, hlogs⟩ h
                | callvalue => exact hbranchCase .valNeZero rfl h
                | cdSizeSub n => exact hbranchCase (.lenNe n) rfl h
                | bool b => exact hbranchCase b rfl h
                | cdSize | cd0 | sel | affine _ _ _ => simp [branchCond] at h
              · cases h
            | _ => simp at h
      | revert =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons off rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons len r =>
            rw [hst0] at h hstk
            cases off with
            | const o =>
              cases o with
              | zero =>
                cases len with
                | const l =>
                  cases l with
                  | zero =>
                    simp only [hstk, SymVal.eval, exec, BitVec.toNat_ofNat,
                      readMemory, List.range, List.map]
                    exact (impliesRevert_sound hg hc h).symm
                  | succ _ => simp at h
                | _ => simp at h
              | succ _ => simp at h
            | _ => simp at h
      | return_ =>
        dsimp only at h
        cases hst0 : st.stack with
        | nil => simp [hst0] at h
        | cons off rest =>
          cases rest with
          | nil => simp [hst0] at h
          | cons len r =>
            rw [hst0] at h hstk
            dsimp only at h
            simp only [hstk, List.map_cons, exec]
            exact checkReturn_sound hg ⟨hc, hpc, hswf, by rw [hstk, hst0], hmem0, hsln, hsls, hlogs⟩ h
      | _ => cases h

private theorem StateMatches.init_holds (goal : Goal) (call : Call) (σ : Storage) :
    StateMatches SymState.init call σ (goalVar goal call σ) (Evm.State.init σ) := by
  have hvlt : goalVar goal call σ < 2 ^ 256 := by
    cases goal <;> simp only [goalVar] <;> exact BitVec.isLt _
  refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
           (fun _ h => nomatch h), (fun _ h => nomatch h), Nat.zero_le _,
           by simp only [SymState.init, PathCond.init, maxU256]; omega,
           by decide⟩,
    rfl, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), (fun _ => rfl),
    (fun _ h => nomatch h), rfl⟩

/-- Main soundness theorem for pure contracts (`u8` addition and piecewise `u16` branches). -/
theorem verifyPure_sound (code sel : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyPure code sel f fuel = true) :
    ∀ (call : Call) (σ : Storage), call.Valid →
      runTx fuel code call σ = Spec.pureTx σ (ofPureMir sel f call.value.toNat call.calldata) := by
  intro call σ hvalid
  simp only [verifyPure] at hok
  split at hok
  · cases hok
  · rename_i hne4
    have hsel4 : sel.length = 4 := by
      by_cases h4 : sel.length = 4
      · exact h4
      · exact absurd (bne_iff_ne.mpr h4) hne4
    cases hana : analyze f with
    | none => simp [hana] at hok
    | some summary =>
      rw [hana] at hok
      exact symExec_sound (fun _ _ hl => buildTrees_lookup_decode code hl)
        (fun _ hm => buildTrees_mem_dests code hm)
        (goal := .pure (Spec.beNat sel) summary) ⟨hsel4, rfl, hana⟩
        fuel SymState.init call σ (Evm.State.init σ) hvalid (StateMatches.init_holds _ call σ) hok

/-- Main soundness theorem for `stored-counter` contracts. -/
theorem verifyStored_sound (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) :
    ∀ (call : Call) (σ : Storage), call.Valid →
      runTx fuel code call σ = Spec.effectToTx σ (ofStoredMir f call.value.toNat call.calldata (σ 0).toNat) := by
  intro call σ hvalid
  simp only [verifyStored] at hok
  split at hok
  · cases hok
  · rename_i htyne
    have hty : f.ty = .u8 := by
      by_cases h8 : f.ty = .u8
      · exact h8
      · exact absurd (bne_iff_ne.mpr h8) htyne
    cases hana : analyze f with
    | none => simp [hana] at hok
    | some summary =>
      rw [hana] at hok
      cases summary with
      | piecewise _ _ _ _ => simp at hok
      | offset ty k maxIn =>
        cases ty with
        | u16 => simp at hok
        | u8 =>
          exact symExec_sound (fun _ _ hl => buildTrees_lookup_decode code hl)
            (fun _ hm => buildTrees_mem_dests code hm)
            (goal := .stored k maxIn) (sel := []) ⟨hty, hana⟩
            fuel SymState.init call σ (Evm.State.init σ) hvalid (StateMatches.init_holds _ call σ) hok

/-! ## Generic `stored-counter` corollaries and multi-call sequence preservation -/

/-- Any invalid slot 0 value (`≥ 256`) causes every call to revert and leaves storage unchanged. -/
theorem verifyStored_invalid_slot (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) (call : Call) (σ : Storage)
    (hvalid : call.Valid) (hbad : 256 ≤ (σ 0).toNat) :
    runTx fuel code call σ = .revert [] ∧ (runTx fuel code call σ).post σ = σ := by
  have htx := verifyStored_sound code f fuel hok call σ hvalid
  have hnot0 : ¬ ((σ 0#256).toNat < 256) := by change ¬ ((σ 0).toNat < 256); omega
  have heff : ofStoredMir f call.value.toNat call.calldata (σ 0).toNat = .revert [] := by
    simp only [ofStoredMir]
    by_cases hv : call.value.toNat ≠ 0 <;> by_cases hg : call.calldata = Spec.getSelector <;>
      by_cases hi : call.calldata = Spec.incrementSelector <;> simp [hv, hg, hi, hnot0]
  rw [htx, heff]
  exact ⟨rfl, rfl⟩

/-- `get()` is strictly read-only, leaves every storage slot untouched, and emits no logs. -/
theorem verifyStored_get_readonly (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) (call : Call) (σ : Storage)
    (hvalid : call.Valid) (hget : call.calldata = Spec.getSelector) :
    (runTx fuel code call σ).post σ = σ ∧
    (call.value.toNat = 0 ∧ (σ 0).toNat < 256 →
      runTx fuel code call σ = .ok (encodeWord (σ 0).toNat) σ []) := by
  have htx := verifyStored_sound code f fuel hok call σ hvalid
  rw [htx]
  constructor
  · simp only [ofStoredMir, hget]
    by_cases hv : call.value.toNat ≠ 0
    · simp [hv, Spec.effectToTx, Tx.post]
    · by_cases h256 : (σ 0#256).toNat < 256 <;> simp [hv, h256, Spec.effectToTx, Tx.post]
  · rintro ⟨hv0, h256⟩
    have h256' : (σ 0#256).toNat < 256 := h256
    simp [ofStoredMir, hget, hv0, h256', Spec.effectToTx]

/-- No call ever modifies any storage slot other than slot 0. -/
theorem verifyStored_untouched (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) (call : Call) (σ : Storage)
    (hvalid : call.Valid) (k : Word) (hk : k ≠ 0) :
    (runTx fuel code call σ).post σ k = σ k := by
  rw [verifyStored_sound code f fuel hok call σ hvalid]
  cases ofStoredMir f call.value.toNat call.calldata (σ 0).toNat with
  | ret d slot =>
    cases slot with
    | none => rfl
    | some n =>
      have hk0 : k ≠ 0#256 := hk
      simp [Spec.effectToTx, Tx.post, Storage.set_ne _ _ hk0]
  | revert d => rfl

/-- Any reverting call restores the initial storage in full. -/
theorem verifyStored_rollback (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) (call : Call) (σ : Storage)
    (hvalid : call.Valid) :
    (∀ r, runTx fuel code call σ = .revert r → (runTx fuel code call σ).post σ = σ) ∧
    (ofStoredMir f call.value.toNat call.calldata (σ 0).toNat = .revert [] →
      runTx fuel code call σ = .revert [] ∧ (runTx fuel code call σ).post σ = σ) := by
  constructor
  · intro r hr; rw [hr]; rfl
  · intro hrev
    rw [verifyStored_sound code f fuel hok call σ hvalid, hrev]
    exact ⟨rfl, rfl⟩

/-- Multi-call execution of a single contract over a sequence of calls. -/
def runTxs (fuel : Nat) (code : List UInt8) (calls : List Call) (σ : Storage) : Storage :=
  calls.foldl (fun s c => (runTx fuel code c s).post s) σ

/-- Reference multi-call storage evolution for `stored-counter`. -/
def storedSeq (f : Func) (calls : List Call) (σ : Storage) : Storage :=
  calls.foldl (fun s c => (Spec.effectToTx s (ofStoredMir f c.value.toNat c.calldata (s 0).toNat)).post s) σ

/-- Counter state relation: slot 0 holds a valid `uint8` value `n`. -/
def CounterRel (n : Nat) (σ : Storage) : Prop :=
  n < 256 ∧ (σ 0).toNat = n

private theorem stored_step_preserves_rel (f : Func) (c : Call) (σ : Storage)
    (hrel : ∃ n, CounterRel n σ) :
    ∃ n', CounterRel n' ((Spec.effectToTx σ (ofStoredMir f c.value.toNat c.calldata (σ 0).toNat)).post σ) := by
  generalize (σ 0).toNat = s0
  simp only [ofStoredMir]
  by_cases hv : c.value.toNat ≠ 0
  · simpa [hv, Spec.effectToTx, Tx.post] using hrel
  · simp only [hv, ↓reduceIte]
    by_cases hg : c.calldata = Spec.getSelector
    · simp only [hg, ↓reduceIte]
      by_cases h256 : s0 < 256 <;> simpa [h256, Spec.effectToTx, Tx.post] using hrel
    · simp only [hg, ↓reduceIte]
      by_cases hi : c.calldata = Spec.incrementSelector
      · simp only [hi, ↓reduceIte]
        by_cases h256 : s0 < 256
        · simp only [h256, ↓reduceIte]
          cases eval f s0 with
          | none => simpa [Spec.effectToTx, Tx.post] using hrel
          | some y =>
            by_cases hy : y < 256
            · refine ⟨y, hy, ?_⟩
              have hy256 : y < 2 ^ 256 := Nat.lt_trans hy (by decide)
              simp only [hy, ↓reduceIte, Spec.effectToTx, Tx.post]
              change ((σ.set 0#256 (BitVec.ofNat 256 y)) 0#256).toNat = y
              rw [Storage.set_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy256]
            · simpa [hy, Spec.effectToTx, Tx.post] using hrel
        · simpa [h256, Spec.effectToTx, Tx.post] using hrel
      · simpa [hi, Spec.effectToTx, Tx.post] using hrel

/-- Any finite sequence of valid calls executes identically to `storedSeq`, leaves every slot
other than slot 0 untouched, and preserves `CounterRel`. -/
theorem verifyStored_seq (code : List UInt8) (f : Func) (fuel : Nat)
    (hok : verifyStored code f fuel = true) (calls : List Call) (σ : Storage)
    (hcalls : ∀ c, c ∈ calls → c.Valid) :
    runTxs fuel code calls σ = storedSeq f calls σ ∧
    (∀ k, k ≠ 0 → runTxs fuel code calls σ k = σ k) ∧
    ((∃ n, CounterRel n σ) → ∃ n', CounterRel n' (runTxs fuel code calls σ)) := by
  induction calls generalizing σ with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun h => h⟩
  | cons c rest ih =>
    have hcvalid : c.Valid := hcalls c (List.mem_cons_self ..)
    have hrest : ∀ c', c' ∈ rest → c'.Valid := fun c' hm => hcalls c' (List.mem_cons_of_mem _ hm)
    have hstep : (runTx fuel code c σ).post σ =
        (Spec.effectToTx σ (ofStoredMir f c.value.toNat c.calldata (σ 0).toNat)).post σ := by
      rw [verifyStored_sound code f fuel hok c σ hcvalid]
    have ⟨heq, hunt, hrel⟩ := ih ((runTx fuel code c σ).post σ) hrest
    have hrun_cons : runTxs fuel code (c :: rest) σ = runTxs fuel code rest ((runTx fuel code c σ).post σ) := rfl
    have hseq_cons : storedSeq f (c :: rest) σ =
        storedSeq f rest ((Spec.effectToTx σ (ofStoredMir f c.value.toNat c.calldata (σ 0).toNat)).post σ) := rfl
    rw [hrun_cons, hseq_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [heq, hstep]
    · intro k hk
      rw [hunt k hk, verifyStored_untouched code f fuel hok c σ hcvalid k hk]
    · intro h0
      apply hrel
      rw [hstep]
      exact stored_step_preserves_rel f c σ h0

/-! ## Creation code verifier -/

theorem verifyCreate_sound (creation runtime : List UInt8)
    (h : verifyCreate creation runtime = true) (call : Call) (σ : Storage) :
    create 8 creation call σ = .ok runtime σ [] := by
  simp only [verifyCreate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hlt, rfl⟩ := h
  exact Proof.create_installs runtime hlt call σ

end BarchanVerify.Proof.AutoVerify

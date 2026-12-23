import BarchanVerify.Prove.Sound.Ops
import BarchanVerify.Proof.Bytes

/-! # Storage and memory (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env} {C : Type} {O : Ops C Bool} {N : Names}

/-! ## Storage -/

theorem hasI_iff {a : Int} {l : List Int} : hasI a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [hasI]
  | cons b l ih => simp [hasI, iEq_iff, ih]

theorem hasT_iff {a : T} {l : List T} : hasT a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [hasT]
  | cons b l ih => simp [hasT, T.same_iff, ih]

private theorem isWord_num {n : Int} (h : 0 ≤ n ∧ n < W) : (T.num n).IsWord E := h

/-- A hash as a linear value is a word, and that word is the entry's slot. -/
private theorem kec_sound (k p : T) :
    (T.lin 1 (.kec k p) (.num 0)).IsWord E ∧
      (T.lin 1 (.kec k p) (.num 0)).word E = entrySlot E.call.keccak (p.word E) (k.word E) := by
  have h : (T.lin 1 (.kec k p) (.num 0)).den E = ofW (entrySlot E.call.keccak (p.word E) (k.word E)) := by
    simp only [T.den, Env.op, Int.one_mul, Int.add_zero]; rfl
  exact ⟨by rw [T.IsWord, h]; exact ofW_range _, by rw [T.word, h, toW_ofW]⟩

private theorem Names.parent_sound (hN : N.Sound E) {p : T} (h : N.parent p = true) :
    p.IsWord E ∧ IsParent E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (p.word E) := by
  unfold Names.parent at h
  split at h
  · rename_i r
    rw [hasI_iff] at h
    exact ⟨isWord_num (hN.roots r h), .inl (List.mem_map_of_mem h)⟩
  · rename_i c k r z
    simp only [Bool.and_eq_true, iEq_iff, hasI_iff, hasT_iff] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
    have := kec_sound (E := E) k (.num r)
    exact ⟨this.1, .inr ⟨_, List.mem_map_of_mem hk, _, List.mem_map_of_mem hr, this.2⟩⟩
  · cases h

/-- An entry that the assumption speaks about. -/
theorem Names.entry_sound (hN : N.Sound E) {s k p : T} (h : N.entry s = some (k, p)) :
    k ∈ N.keys ∧ k.IsWord E ∧ p.IsWord E ∧ s.IsWord E ∧
      IsParent E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (p.word E) ∧
      s.word E = entrySlot E.call.keccak (p.word E) (k.word E) := by
  unfold Names.entry at h
  split at h
  · rename_i c k' p' z
    rw [cond_eq_ite] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, iEq_iff, hasT_iff] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hp⟩ := hc
      have hs := kec_sound (E := E) k p
      have hp := Names.parent_sound hN hp
      exact ⟨hk, hN.keys _ hk, hp.1, hs.1, hp.2, hs.2⟩
    · cases h
  · cases h

/-- An entry's slot is not a field's. -/
private theorem Names.entry_ne_root (hN : N.Sound E) {s k p : T} {r : Int} (h : N.entry s = some (k, p))
    (hr : hasI r N.roots = true) : s.den E ≠ (T.num r).den E := by
  obtain ⟨hk, -, -, -, hp, hs⟩ := Names.entry_sound hN h
  intro he
  refine hN.separate.apart _ (List.mem_map_of_mem hk) _ hp ?_
  rw [← hs, T.word, he]
  exact List.mem_map_of_mem (hasI_iff.1 hr)

theorem slotEq_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {n : Nat} {Γ : Ctx} {a b : T} {c : C} {k}
    (h : Ctx.holds E Γ) (ha : a.IsWord E) (hb : b.IsWord E) (hk : slotEq O N n Γ a b c k = true) :
    After E k fun v => (v = true ↔ a.den E = b.den E) := by
  induction n generalizing Γ a b c k with
  | zero => exact decideEq_sound hO hE h hk
  | succ n ih =>
    unfold slotEq at hk
    rw [cond_eq_ite] at hk
    split at hk
    · rename_i hs
      rw [T.same_iff] at hs
      exact ⟨Γ, true, c, h, by simp [hs], hk⟩
    · split at hk
      · rename_i x p y q hx hy
        obtain ⟨hxk, hxw, hpw, -, hp, hxs⟩ := Names.entry_sound hN hx
        obtain ⟨hyk, hyw, hqw, -, hq, hys⟩ := Names.entry_sound hN hy
        have key : a.den E = b.den E ↔ x.den E = y.den E ∧ p.den E = q.den E := by
          rw [← ha.word_inj hb, ← hxw.word_inj hyw, ← hpw.word_inj hqw, hxs, hys]
          exact ⟨hN.separate.distinct _ (List.mem_map_of_mem hxk) _ (List.mem_map_of_mem hyk) _ _ hp hq,
            fun ⟨h, h'⟩ => by rw [h, h']⟩
        obtain ⟨Δ, e, d, hΔ, he, hk⟩ := ih h hpw hqw hk
        cases e with
        | false => exact ⟨Δ, false, d, hΔ, by simp [key, ← he], hk⟩
        | true =>
          obtain ⟨Δ', v, d', hΔ', hv, hk⟩ := decideEq_sound hO hE hΔ hk
          exact ⟨Δ', v, d', hΔ', by simp [hv, key, ← he], hk⟩
      · rename_i hx _
        split at hk
        · rw [cond_eq_ite] at hk
          split at hk
          · rename_i hr
            exact ⟨Γ, false, c, h, by simpa using Names.entry_ne_root hN hx hr, hk⟩
          · exact decideEq_sound hO hE h hk
        · exact decideEq_sound hO hE h hk
      · rename_i _ hy
        split at hk
        · rw [cond_eq_ite] at hk
          split at hk
          · rename_i hr
            exact ⟨Γ, false, c, h, by simpa using (Names.entry_ne_root hN hy hr).symm, hk⟩
          · exact decideEq_sound hO hE h hk
        · exact decideEq_sound hO hE h hk
      · exact decideEq_sound hO hE h hk

theorem readSlot_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {key : T} {w : List (T × T)} {Γ : Ctx} {c : C} {k}
    (h : Ctx.holds E Γ) (hkey : key.IsWord E) (hw : WritesOk E w) (hk : readSlot O N key w Γ c k = true) :
    After E k fun t => t.IsWord E ∧ t.word E = writeAll E w (key.word E) := by
  induction w generalizing Γ c with
  | nil =>
    refine ⟨Γ, _, c, h, ?_, hk⟩
    rw [cond_eq_ite]
    split
    · rename_i hf
      rw [writeAll, hN.fresh hf]
      exact ⟨isWord_num ⟨Int.le_refl 0, by decide⟩, rfl⟩
    · have hd : (T.atom (.sload key)).den E = ofW (E.σ (key.word E)) := by rw [T.den_atom]; rfl
      exact ⟨by rw [T.IsWord, hd]; exact ofW_range _, by rw [T.word, hd, toW_ofW]; rfl⟩
  | cons p w ih =>
    obtain ⟨s, v⟩ := p
    obtain ⟨hs, hv⟩ := hw (s, v) (List.mem_cons_self ..)
    obtain ⟨Δ, e, d, hΔ, he, hk⟩ := slotEq_sound hO hE hN h hkey hs hk
    rw [← hkey.word_inj hs] at he
    cases e with
    | true => exact ⟨Δ, v, d, hΔ, ⟨hv, by rw [writeAll, he.1 rfl, Storage.set_eq]⟩, hk⟩
    | false =>
      rw [writeAll, Storage.set_ne _ _ (by simpa using he)]
      exact ih hΔ (fun p hp => hw p (List.mem_cons_of_mem _ hp)) hk

/-! ## Bytes -/

private theorem beNat_inj : ∀ {a b : List UInt8}, a.length = b.length → Spec.beNat a = Spec.beNat b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [Proof.beNat_cons, Proof.beNat_cons, hl] at h
    have ha := Proof.beNat_lt a
    have hb := Proof.beNat_lt b
    rw [hl] at ha
    have hp : 0 < 256 ^ b.length := Nat.pow_pos (by decide)
    have hd := congrArg (· / 256 ^ b.length) h
    simp only [Nat.mul_comm _ (256 ^ b.length), Nat.mul_add_div hp, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      Nat.add_zero] at hd
    rw [hd] at h
    rw [UInt8.toNat_inj.1 hd, beNat_inj hl (Nat.add_left_cancel h)]

private theorem ofBytes_toBytes (w : Word) : ofBytes (toBytes w) = w := by
  rw [Proof.ofBytes_eq, Proof.beNat_toBytes, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem beNat_word {l : List UInt8} (h : l.length = 32) : Spec.beNat l < 2 ^ 256 := by
  have := Proof.beNat_lt l
  rwa [h, show (256 ^ 32 : Nat) = 2 ^ 256 from rfl] at this

private theorem toBytes_ofBytes {l : List UInt8} (h : l.length = 32) : toBytes (ofBytes l) = l :=
  beNat_inj (by rw [Proof.toBytes_length, h])
    (by rw [Proof.beNat_toBytes, Proof.ofBytes_toNat, Nat.mod_eq_of_lt (beNat_word h)])

private theorem byteOf_ofBytes (f : Nat → UInt8) {i : Nat} (hi : i < 32) :
    byteOf (ofBytes ((List.range 32).map f)) i = f i := by
  have h := toBytes_ofBytes (l := (List.range 32).map f) (by simp)
  exact List.map_inj_left.1 h i (List.mem_range.2 hi)

private theorem readMemory_length (m : Memory) (off len : Nat) : (readMemory m off len).length = len := by
  simp [readMemory]

private theorem readMemory_succ (m : Memory) (off n : Nat) :
    readMemory m off (n + 1) = m off :: readMemory m (off + 1) n := by
  simp only [readMemory, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; omega

/-- Reading a word gives `w` when memory holds its bytes. -/
private theorem readMemory_eq {m : Memory} {off : Nat} {w : Word} (h : ∀ i < 32, m (off + i) = byteOf w i) :
    readMemory m off 32 = toBytes w :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-! ## Memory. `code` is what `Cell.code` and `Piece.code` copy from. -/

variable {code : List UInt8} {m : List Cell}

theorem readMemory_word (m : Memory) (off : Nat) : readMemory m off 32 = toBytes (ofBytes (readMemory m off 32)) :=
  (toBytes_ofBytes (readMemory_length ..)).symm

theorem readMemory_append (m : Memory) (off a b : Nat) :
    readMemory m off (a + b) = readMemory m off a ++ readMemory m (off + a) b := by
  simp [readMemory, List.range_add, Function.comp_def, Nat.add_assoc]

private theorem memByte_sound (hm : ∀ c ∈ m, c.Words E) {a b : Nat} (h : memByte m a = some b) :
    b < 256 ∧ memOf E code m a = UInt8.ofNat b := by
  induction m with
  | nil => cases h; exact ⟨by decide, rfl⟩
  | cons c m ih =>
    have ih := ih (fun c hc => hm c (List.mem_cons_of_mem _ hc))
    cases c with
    | word o t =>
      simp only [memByte, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      simp only [memOf, mstore]
      split at h
      · rename_i hr
        rw [if_pos hr]
        split at h
        · rename_i n
          cases h
          refine ⟨Nat.mod_lt _ (by decide), ?_⟩
          have hw : (T.num (.ofNat n)).word E = BitVec.ofNat 256 n := BitVec.ofInt_natCast 256 n
          rw [hw, Proof.byteOf_eq, BitVec.toNat_ofNat, byteAtN,
            Nat.mod_eq_of_lt (Int.ofNat_lt.1 (hm _ (List.mem_cons_self ..)).2)]
        · cases h
      · rename_i hr
        rw [if_neg hr]
        exact ih h
    | code d o l =>
      simp only [memByte, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      simp only [memOf, Evm.codecopy]
      split at h
      · cases h
      · rename_i hr
        rw [if_neg hr]
        exact ih h

private theorem memExact_sound (hm : ∀ c ∈ m, c.Words E) {off : Nat} {t : T} (h : memExact m off = some t) :
    t.IsWord E ∧ ∀ i < 32, memOf E code m (off + i) = byteOf (t.word E) i := by
  induction m with
  | nil =>
    cases h
    refine ⟨isWord_num ⟨Int.le_refl 0, by decide⟩, fun i _ => ?_⟩
    rw [show (T.num 0).word E = 0 from rfl, Proof.byteOf_eq]
    simp [memOf]
  | cons c m ih =>
    have hm' := fun c hc => hm c (List.mem_cons_of_mem _ hc)
    cases c with
    | word o u =>
      simp only [memExact, cond_eq_ite, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      split at h
      · rename_i ho
        cases h
        subst ho
        refine ⟨hm _ (List.mem_cons_self ..), fun i hi => ?_⟩
        rw [memOf, mstore, if_pos (by omega), Nat.add_sub_cancel_left]
      · split at h
        · refine ⟨(ih hm' h).1, fun i hi => ?_⟩
          rw [memOf, mstore, if_neg (by omega)]
          exact (ih hm' h).2 i hi
        · cases h
    | code d o l =>
      simp only [memExact, cond_eq_ite, Bool.or_eq_true, Nat.ble_eq] at h
      split at h
      · refine ⟨(ih hm' h).1, fun i hi => ?_⟩
        rw [memOf, Evm.codecopy, if_neg (by omega)]
        exact (ih hm' h).2 i hi
      · cases h

private theorem memBytes_sound {n a acc r : Nat} (hm : ∀ c ∈ m, c.Words E) (h : memBytes m n a acc = some r) :
    r = acc * 256 ^ n + Spec.beNat (readMemory (memOf E code m) a n) := by
  induction n generalizing a acc with
  | zero => cases h; simp [readMemory, Spec.beNat]
  | succ n ih =>
    rw [memBytes] at h
    split at h
    · rename_i b hb
      obtain ⟨hlt, hb⟩ := memByte_sound (E := E) (code := code) hm hb
      rw [ih h, readMemory_succ, Proof.beNat_cons, readMemory_length, hb, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt,
        Nat.add_mul, Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]
    · cases h

private theorem memCode_sound {a o l : Nat} (h : memCode m a = some (o, l)) {i : Nat} (hi : i < l) :
    memOf E code m (a + i) = byteAt code (o + i) := by
  unfold memCode at h
  split at h
  · simp only [cond_eq_ite, Nat.beq_eq] at h
    split at h
    · rename_i hd
      cases h
      subst hd
      rw [memOf, Evm.codecopy, if_pos (by omega), Nat.add_sub_cancel_left]
    · cases h
  · cases h

theorem memWord_sound (hm : ∀ c ∈ m, c.Words E) {off : Nat} {t : T} (h : memWord m off = some t) :
    t.IsWord E ∧ ofBytes (readMemory (memOf E code m) off 32) = t.word E := by
  unfold memWord at h
  split at h
  · rename_i u hu
    cases h
    obtain ⟨hw, hb⟩ := memExact_sound (code := code) hm hu
    exact ⟨hw, by rw [readMemory_eq hb, ofBytes_toBytes]⟩
  · split at h
    · rename_i n hn
      cases h
      have hn := memBytes_sound (code := code) hm hn
      rw [Nat.zero_mul, Nat.zero_add] at hn
      have hlt := beNat_word (readMemory_length (memOf E code m) off 32)
      rw [← hn] at hlt
      refine ⟨isWord_num ⟨Int.natCast_nonneg n, Int.ofNat_lt.2 hlt⟩, ?_⟩
      rw [Proof.ofBytes_eq, ← hn]
      exact (BitVec.ofInt_natCast 256 n).symm
    · cases h

private theorem piecesOf_cons (p : Piece) (ps : List Piece) :
    piecesOf E code (p :: ps) = p.bytes E code ++ piecesOf E code ps := rfl

theorem readPieces_sound (hm : ∀ c ∈ m, c.Words E) {n off len : Nat} {ps : List Piece}
    (h : readPieces m n off len = some ps) : readMemory (memOf E code m) off len = piecesOf E code ps := by
  induction n generalizing off len ps with
  | zero =>
    cases len with
    | zero => cases h; rfl
    | succ => cases h
  | succ n ih =>
    cases len with
    | zero => cases h; rfl
    | succ len =>
      -- Each piece covers the first `l` bytes, and the rest follows by induction.
      have step {l : Nat} {p : Piece} (hl : l ≤ len + 1)
          (hp : readMemory (memOf E code m) off l = p.bytes E code)
          (h : (readPieces m n (off + l) (len + 1 - l)).map (p :: ·) = some ps) :
          readMemory (memOf E code m) off (len + 1) = piecesOf E code ps := by
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [piecesOf_cons, ← ih hq, ← hp, ← readMemory_append, Nat.add_sub_cancel' hl]
      rw [readPieces] at h
      · split at h
        · rename_i t ht
          rw [cond_eq_ite] at ht
          split at ht
          · rename_i hl
            exact step (Nat.le_of_ble_eq_true hl) (readMemory_eq (memExact_sound hm ht).2) h
          · cases ht
        · split at h
          · rename_i b hb
            refine step (Nat.le_add_left 1 len) ?_ h
            rw [readMemory_succ, (memByte_sound hm hb).2]; rfl
          · split at h
            · rename_i o l hc
              simp only [cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
              split at h
              · rename_i hl
                exact step (p := .code o l) hl.2 (List.map_congr_left fun i hi => memCode_sound hc (List.mem_range.1 hi)) h
              · cases h
            · cases h
      · simp

/-- A word that the code keeps as data is what copying its bytes stores. -/
theorem dataWord_sound {d o w : Nat} (h : (ofBytes ((List.range 32).map fun i => byteAt code (o + i))).toNat = w) :
    (T.num (.ofNat w)).IsWord E ∧ memOf E code (.word d (.num (.ofNat w)) :: m) = Evm.codecopy (memOf E code m) code d o 32 := by
  subst h
  refine ⟨ofW_range _, funext fun a => ?_⟩
  rw [memOf, mstore, Evm.codecopy]
  split
  · rw [show (T.num (.ofNat _)).word E = _ from toW_ofW _, byteOf_ofBytes (fun i => byteAt code (o + i)) (by omega)]
  · rfl

/-- One word and then `n` more are a stretch of `n + 1` words whose bytes `f` gives. -/
private theorem memory_cons {M M' : Memory} {f : Nat → UInt8} {dst n : Nat} {w : Word}
    (hw : ∀ i < 32, byteOf w i = f i)
    (h : ∀ a, M' a = if dst + 32 ≤ a ∧ a < dst + 32 + 32 * n then f (32 + (a - (dst + 32))) else M a) (a : Nat) :
    mstore M' dst w a = if dst ≤ a ∧ a < dst + 32 * (n + 1) then f (a - dst) else M a := by
  rw [mstore]
  split
  · rw [if_pos (by omega), hw _ (by omega)]
  · rw [h a]
    split
    · rw [if_pos (by omega)]; congr 1; omega
    · rw [if_neg (by omega)]

theorem readWords_sound (hm : ∀ c ∈ m, c.Words E) {n off dst : Nat} {w : List Cell} (h : readWords m n off dst = some w) :
    (∀ c ∈ w ++ m, c.Words E) ∧ memOf E code (w ++ m) = mcopy (memOf E code m) dst off (32 * n) := by
  induction n generalizing off dst w with
  | zero => cases h; exact ⟨hm, funext fun a => by rw [mcopy, if_neg (by omega)]; rfl⟩
  | succ n ih =>
    rw [readWords] at h
    split at h
    · rename_i t r ht hr
      cases h
      obtain ⟨hw, hb⟩ := memWord_sound (code := code) hm ht
      obtain ⟨hc, he⟩ := ih hr
      refine ⟨List.forall_mem_cons.2 ⟨hw, hc⟩, funext ?_⟩
      refine memory_cons (f := fun i => memOf E code m (off + i)) (fun i hi => ?_) fun a => ?_
      · rw [← hb]; exact byteOf_ofBytes _ hi
      · refine (congrFun he a).trans ?_
        rw [mcopy]; simp only [Nat.add_assoc]
    · cases h

private theorem argWords_bytes (hm : ∀ c ∈ m, c.Words E) (n i dst : Nat) :
    (∀ c ∈ argWords n i dst ++ m, c.Words E) ∧ ∀ a, memOf E code (argWords n i dst ++ m) a =
      if dst ≤ a ∧ a < dst + 32 * n then byteAt E.args (32 * i + (a - dst)) else memOf E code m a := by
  induction n generalizing i dst with
  | zero => exact ⟨hm, fun a => by rw [if_neg (by omega)]; rfl⟩
  | succ n ih =>
    obtain ⟨hc, he⟩ := ih (i + 1) (dst + 32)
    have hd : (T.atom (.arg i)).den E = ofW (calldataload E.args (32 * i)) := by rw [T.den_atom]; rfl
    refine ⟨List.forall_mem_cons.2 ⟨?_, hc⟩, ?_⟩
    · show T.IsWord E _
      rw [T.IsWord, hd]; exact ofW_range _
    · refine memory_cons (f := fun j => byteAt E.args (32 * i + j)) (fun j hj => ?_) fun a => ?_
      · rw [T.word, hd, toW_ofW]; exact byteOf_ofBytes _ hj
      · refine (he a).trans ?_
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Copying the constructor arguments, which follow the known code. -/
theorem argWords_sound (_hE : E.Valid) (hm : ∀ c ∈ m, c.Words E) {known : List UInt8} (hc : code = known ++ E.args)
    {n dst : Nat} : (∀ c ∈ argWords n 0 dst ++ m, c.Words E) ∧
      memOf E code (argWords n 0 dst ++ m) = Evm.codecopy (memOf E code m) code dst known.length (32 * n) := by
  obtain ⟨hw, he⟩ := argWords_bytes (code := code) hm n 0 dst
  refine ⟨hw, funext fun a => ?_⟩
  have hb (i : Nat) : byteAt code (known.length + i) = byteAt E.args i := by
    simp [hc, byteAt, List.getElem?_append_right]
  rw [he, Evm.codecopy, hb, Nat.mul_zero, Nat.zero_add]

end BarchanVerify.Prove

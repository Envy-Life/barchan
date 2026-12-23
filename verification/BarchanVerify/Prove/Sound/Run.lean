import BarchanVerify.Prove.Sound.Exec

/-! # Whole frames and joined paths (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm Proof.Exec

variable {E : Env} {N : Names} {P : Code} {code : List UInt8} {long : Nat}

/-! ## The code -/

private theorem BlockTree.all_find {f : Nat → Block → Bool} {pc : Nat} {b : Block} {t : BlockTree}
    (h : t.all f = true) (hf : t.find pc = some b) : f pc b = true := by
  induction t with
  | leaf => cases hf
  | node k b' l r ihl ihr =>
    simp only [BlockTree.all, Bool.and_eq_true] at h
    simp only [BlockTree.find, cond_eq_ite] at hf
    split at hf
    next hk => cases hf; exact Nat.eq_of_beq_eq_true hk ▸ h.1.1
    next =>
      split at hf
      · exact ihl h.1.2 hf
      · exact ihr h.2 hf

private theorem Code.ok_blocks {t : Proof.DecodeTree.InstrTree} {known : List UInt8} (h : P.ok known t long = true)
    (hl : ∀ {q i}, P.look t q = some i → decode code q = i) {pc : Nat} {b : Block} (hb : P.blocks.find pc = some b) :
    b.size ≤ long ∧ ∃ look : Nat → Option Instr, b.isAt look pc = true ∧ ∀ {q i}, look q = some i → decode code q = i := by
  simp only [Code.ok, Bool.and_eq_true] at h
  have := BlockTree.all_find h.2 hb
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.2, P.look t, this.1, hl⟩

/-- A data word is what the bytes at its offset spell, whatever follows the known code. -/
private theorem Code.ok_words {t : Proof.DecodeTree.InstrTree} {known rest : List UInt8} (h : P.ok known t long = true) {o w : Nat}
    (hw : P.word o = some w) : (ofBytes ((List.range 32).map fun i => byteAt (known ++ rest) (o + i))).toNat = w := by
  simp only [Code.ok, Bool.and_eq_true] at h
  have hm : ∀ {l : List (Nat × Nat)}, Code.word.go o l = some w → (o, w) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons p l ih =>
      intro h
      simp only [Code.word.go, cond_eq_ite] at h
      split at h
      · next he => cases h; rw [← Nat.eq_of_beq_eq_true he]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  have := List.all_eq_true.1 h.1.2 _ (hm hw)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this
  obtain ⟨hl, he⟩ := this
  have hb : (List.range 32).map (fun i => byteAt (known ++ rest) (o + i)) = (known.drop o).take 32 := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have : i < 32 := by simpa using hi
    simp [byteAt, List.getElem?_append_left (show o + i < known.length by omega), List.getElem?_eq_getElem (show o + i < known.length by omega)]
  have hlt := Proof.beNat_lt ((known.drop o).take 32)
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega), show (256 ^ 32 : Nat) = 2 ^ 256 from rfl] at hlt
  rw [hb, Proof.ofBytes_toNat, Nat.mod_eq_of_lt hlt, he]

/-- The check of a build establishes what the executor assumes of the code. -/
theorem Code.ok_runtime {t : Proof.DecodeTree.InstrTree} (h : P.ok code t long = true) (hc : P.creation = false)
    (hl : code.length < 2 ^ 256) : CodeRel E P code long := by
  have h' := h
  simp only [Code.ok, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨hd, hn⟩, -⟩, -⟩ := h'
  refine ⟨Proof.DecodeTree.mem_dests_of_tree hd, Code.ok_blocks h fun hq => ?_, hl,
    fun hw => by simpa using Code.ok_words (rest := []) h hw,
    fun _ => Nat.eq_of_beq_eq_true hn, fun h => by simp [hc] at h⟩
  simp only [Code.look, hc, cond_false] at hq
  exact Proof.DecodeTree.decode_of_tree hd hq

theorem Code.ok_creation {t : Proof.DecodeTree.InstrTree} {known : List UInt8} (h : P.ok known t long = true)
    (hc : P.creation = true) (hd : E.call.calldata = []) (hl : (known ++ E.args).length < 2 ^ 256) :
    CodeRel E P (known ++ E.args) long := by
  have h' := h
  simp only [Code.ok, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨ht, hn⟩, -⟩, -⟩ := h'
  have hn := Nat.eq_of_beq_eq_true hn
  refine ⟨Proof.DecodeTree.mem_dests_of_tree_append ht, Code.ok_blocks h fun {q i} hq => ?_, hl, Code.ok_words h,
    fun h => by simp [hc] at h, fun _ => ⟨hd, known, rfl, hn⟩⟩
  simp only [Code.look, hc, cond_true] at hq
  cases hb : Nat.ble (q + 33) P.length <;> rw [hb] at hq
  · cases hq
  · exact Proof.DecodeTree.decode_of_tree_append ht hq (hn ▸ Nat.le_of_ble_eq_true hb)

/-! ## One block -/

private theorem Ends.steps {n m k : Nat} {st st' : State} {s : Effects} {e : Ending}
    (hs : Steps code (jumpdests code) E.call m st st') (h : Ends E code n st' s e) (hk : m + n ≤ k) :
    Ends E code k st s e :=
  let ⟨f, hf, h⟩ := h
  ⟨f, (hs.halts hf).mono hk, h⟩

private theorem word_num {d : Nat} (h : T.IsWord E (.num (.ofNat d))) : (T.word E (.num (.ofNat d))).toNat = d := by
  have h : d < 2 ^ 256 := Int.ofNat_lt.mp h.2
  show (BitVec.ofInt 256 (d : Int)).toNat = d
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `st` is about to run a `JUMPI` to `d` on the condition `t`, with `s` below it. -/
private structure AtBranch (E : Env) (code : List UInt8) (d next : Nat) (t : T) (Γ : Ctx) (s : List T) (m : List Cell)
    (e : Effects) (st : State) : Prop where
  holds : Ctx.holds E Γ
  rel : ∃ pc, next = pc + 1 ∧ decode code pc = .jumpi ∧ Rel E code pc (.num (.ofNat d) :: t :: s) m e st

/-- What a block that starts in `st` does within `n` steps: go on, reach a branch, or end the frame. -/
private inductive BlockDoes (E : Env) (code : List UInt8) (Q : Exits (Cert SState) Bool) (n : Nat) (st : State) : Prop where
  | goto {k d st'} (hn : k ≤ n) (hs : Steps code (jumpdests code) E.call k st st') (h : Goes E code (Q.goto d) d st')
  | branch {k d next t Γ s m e c st'} (hn : k < n) (hs : Steps code (jumpdests code) E.call k st st')
      (h : AtBranch E code d next t Γ s m e st') (hk : Q.branch d next t Γ s m e c = true)
  | stop {Γ e r c} (h : Ctx.holds E Γ) (he : Ends E code n st e r) (hk : Q.stop Γ e r c = true)

private theorem BlockDoes.cons {Q : Exits (Cert SState) Bool} {n : Nat} {st st' : State}
    (hs : step code (jumpdests code) E.call st = .inl st') (h : BlockDoes E code Q n st') : BlockDoes E code Q (n + 1) st := by
  cases h with
  | goto hn hs' h => exact .goto (Nat.succ_le_succ hn) (hs'.cons hs) h
  | branch hn hs' h hk => exact .branch (Nat.succ_lt_succ hn) (hs'.cons hs) h hk
  | stop h he hk => exact .stop h (he.steps ((Steps.refl st').cons hs) (by omega)) hk

/-- A jump keeps everything but the program counter and the top of the stack. -/
private theorem Rel.move {pc p q : Nat} {s r : List T} {m : List Cell} {e : Effects} {st : State}
    (hr : Rel E code pc s m e st) (hp : p = q) (hs : ∀ t ∈ r, t ∈ s) :
    Rel E code q r m e { st with pc := p, stack := r.map (·.word E) } :=
  { hr with pc := hp, stack := rfl, stackWords := fun t ht => hr.stackWords t (hs t ht) }

private theorem step_jump {pc : Nat} {d : Word} {r : List Word} {st : State} (hp : st.pc = pc)
    (hi : decode code pc = .jump) (hs : st.stack = d :: r) (hd : d.toNat ∈ jumpdests code) :
    step code (jumpdests code) E.call st = .inl { st with pc := d.toNat, stack := r } := by
  simp only [step, hp, hi, Evm.exec, hs, Evm.exec.jumpTo, if_pos hd]

private theorem runBlock_sound (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {Q : Exits (Cert SState) Bool} {start : Nat} {look : Nat → Option Instr}
    (hl : ∀ {q i}, look q = some i → decode code q = i) :
    ∀ (b : Block) {pc : Nat} {st : State}, b.isAt look pc = true →
      Goes E code (runBlock (Cert.ops SState) N P Q start b) pc st → BlockDoes E code Q b.size st := by
  have hO := Cert.ops_sound SState hE
  intro b
  induction b with
  | step i b ih =>
    intro pc st hb ⟨Γ, s, m, e, c, h, hr, hk⟩
    simp only [Block.isAt, Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨⟨hi, hj⟩, hb⟩ := hb
    split at hi
    next j hq =>
      cases of_decide_eq_true hi
      -- `exec` is given the start of the block instead of `pc`. Only `fail` gets it, which ignores it here.
      obtain ⟨st', hs, hg⟩ := exec_sound hO hE hN hP h hr (hl hq) hj hk
      exact (ih hb hg).cons hs
    next => cases hi
  | fall next =>
    intro pc st hb hg
    cases Nat.eq_of_beq_eq_true hb
    exact .goto (Nat.zero_le _) (Steps.refl st) hg
  | halt i =>
    intro pc st hb ⟨Γ, s, m, e, c, h, hr, hk⟩
    simp only [Block.isAt, Bool.and_eq_true] at hb
    obtain ⟨hi, -⟩ := hb
    split at hi
    next j hq =>
      cases of_decide_eq_true hi
      obtain ⟨Γ', r, c', h', hs, hk⟩ := finish_sound hO hE h hr (hl hq) hk
      exact .stop h' ⟨_, .of_step hs, rfl, fun _ _ => ⟨hr.storage, hr.logs, hr.writes⟩⟩ hk
    next => cases hi
  | jump =>
    intro pc st hb ⟨Γ, s, m, e, c, h, hr, hk⟩
    simp only [Block.isAt] at hb
    split at hb
    next hq =>
      simp only [runBlock] at hk
      split at hk
      next d r =>
        cases hd : P.dests.mem d <;> rw [hd] at hk
        · exact (hO.fail h hk).elim
        · have hw := word_num (hr.stackWords _ (List.mem_cons_self ..))
          refine .goto (Nat.le_refl 1) ((Steps.refl _).cons (step_jump hr.pc (hl hq) hr.stack ?_))
            ⟨Γ, r, m, e, c, h, hr.move hw fun _ => List.mem_cons_of_mem _, hk⟩
          exact hw.symm ▸ hP.dests hd
      next => exact (hO.fail h hk).elim
    next => cases hb
  | jumpi next =>
    intro pc st hb ⟨Γ, s, m, e, c, h, hr, hk⟩
    simp only [Block.isAt, Bool.and_eq_true] at hb
    obtain ⟨hi, hn⟩ := hb
    split at hi
    next hq =>
      simp only [runBlock] at hk
      split at hk
      next => exact .branch (Nat.zero_lt_one) (Steps.refl st) ⟨h, pc, Nat.eq_of_beq_eq_true hn, hl hq, hr⟩ hk
      next => exact (hO.fail h hk).elim
    next => cases hi

/-- One way of a branch, and the machine goes it. -/
private theorem side_sound (hE : E.Valid) (hP : CodeRel E P code long) {go : Nat → Next (Cert SState) Bool}
    {start d next : Nat} {t : T} {Γ : Ctx} {s : List T} {m : List Cell} {e : Effects} {c : Cert SState} {st : State}
    (h : AtBranch E code d next t Γ s m e st) (hk : side (Cert.ops SState) P go start d next t Γ s m e c = true) :
    ∃ p st', step code (jumpdests code) E.call st = .inl st' ∧ Goes E code (go p) p st' := by
  have hO := Cert.ops_sound SState hE
  obtain ⟨h, pc, rfl, hi, hr⟩ := h
  have ht := hr.stackWords t (by simp)
  have hrest : ∀ u ∈ s, u ∈ .num (.ofNat d) :: t :: s := fun _ hu => by simp [hu]
  obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_sound hO hE h hk
  have hz : t.word E = 0 ↔ t.den E = 0 := by
    have h0 : T.IsWord E (.num 0) := ⟨Int.le_refl 0, show (0 : Int) < W by decide⟩
    exact ht.word_inj h0
  cases v
  · have hc : t.word E = 0 := hz.mpr (Decidable.byContradiction fun hn => nomatch hv.mpr hn)
    refine ⟨pc + 1, { st with pc := st.pc + 1, stack := s.map (·.word E) }, ?_, Γ, s, m, e, c, h,
      hr.move (congrArg (· + 1) hr.pc) hrest, hk⟩
    simp only [step, hr.pc, hi, Evm.exec, hr.stack, List.map_cons, hc, if_true]
  · have hc : t.word E ≠ 0 := fun hn => hv.mp rfl (hz.mp hn)
    dsimp only [cond_true] at hk
    cases hd : P.dests.mem d <;> rw [hd] at hk
    · exact (hO.fail h hk).elim
    · have hw := word_num (hr.stackWords _ (List.mem_cons_self ..))
      refine ⟨d, { st with pc := (T.word E (.num (.ofNat d))).toNat, stack := s.map (·.word E) }, ?_, Γ, s, m, e, c, h,
        hr.move hw hrest, hk⟩
      have hm : (T.word E (.num (.ofNat d))).toNat ∈ jumpdests code := hw.symm ▸ hP.dests hd
      simp only [step, hr.pc, hi, Evm.exec, hr.stack, List.map_cons, if_neg hc, Evm.exec.jumpTo, if_pos hm]

/-! ## Joins -/

private theorem sameList_eq {α : Type} {f : α → α → Bool} (hf : ∀ {a b}, f a b = true → a = b) :
    ∀ {l r : List α}, sameList f l r = true → l = r
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [sameList, Bool.and_eq_true] at h
    rw [hf h.1, sameList_eq hf h.2]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem Cell.same_eq {a b : Cell} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Cell.same, Bool.and_eq_true, Bool.false_eq_true, T.same_iff, Nat.beq_eq] at h
  · rw [h.1, h.2]
  · rw [h.1.1, h.1.2, h.2]

private theorem Piece.same_eq {a b : Piece} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Piece.same, Bool.and_eq_true, Bool.false_eq_true, T.same_iff, Nat.beq_eq] at h
  · rw [h]
  · rw [h]
  · rw [h.1, h.2]

private theorem SState.sameRest_eq {s t : SState} (h : s.sameRest t = true) :
    s.pc = t.pc ∧ s.memory = t.memory ∧ s.effects = t.effects := by
  simp only [SState.sameRest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp, hm⟩, hw⟩, hl⟩ := h
  have hw := sameList_eq (fun {a b} h => by
    simp only [Bool.and_eq_true, T.same_iff] at h
    exact Prod.ext h.1 h.2) hw
  have hl := sameList_eq (fun {a b} h => by
    simp only [Bool.and_eq_true] at h
    cases a; cases b
    rw [SLog.mk.injEq]
    exact ⟨sameList_eq T.same_iff.mp h.1, sameList_eq Piece.same_eq h.2⟩) hl
  refine ⟨Nat.eq_of_beq_eq_true hp, sameList_eq Cell.same_eq hm, ?_⟩
  cases hs : s.effects; cases ht : t.effects
  rw [hs, ht] at hw hl
  exact Effects.mk.injEq .. ▸ ⟨hw, hl⟩

private theorem eqStack_sound (hE : E.Valid) {k : Ctx → Cert SState → Bool} :
    ∀ {l r : List T} {Γ : Ctx} {c : Cert SState}, Ctx.holds E Γ → Cert.eqStack Γ l r c k = true →
      l.map (·.den E) = r.map (·.den E) ∧ Then E k
  | [], [], Γ, c, h, hk => ⟨rfl, Γ, c, h, hk⟩
  | a :: l, b :: r, Γ, c, h, hk => by
    simp only [Cert.eqStack] at hk
    cases hs : T.same a b <;> rw [hs] at hk
    · obtain ⟨hab, Γ, c, h, hk⟩ := (Cert.ops_sound SState hE).must (w := .certificate) h hk
      have ⟨hl, hk⟩ := eqStack_sound hE h hk
      have hab : (T.sub a b).den E = 0 := hab
      rw [T.den_sub] at hab
      exact ⟨by rw [List.map_cons, List.map_cons, hl, show a.den E = b.den E by omega], hk⟩
    · have ⟨hl, hk⟩ := eqStack_sound hE h hk
      exact ⟨by rw [List.map_cons, List.map_cons, hl, T.same_iff.mp hs], hk⟩
  | [], _ :: _, _, _, _, hk | _ :: _, [], _, _, _, hk => nomatch hk

private theorem allKnown_sound (hE : E.Valid) : ∀ {gs : List Lit} {Γ : Ctx} {c : Cert SState}, Ctx.holds E Γ →
    Cert.allKnown Γ gs c = true → Ctx.holds E gs
  | [], _, _, _, _ => Ctx.holds_nil
  | g :: gs, Γ, c, h, hk => by
    simp only [Cert.allKnown] at hk
    obtain ⟨hg, Γ, c, h, hk⟩ := (Cert.ops_sound SState hE).must (w := .certificate) h hk
    exact Ctx.holds_cons.mpr ⟨hg, allKnown_sound hE h hk⟩

/-- If a guard fails, the certificate has a case for the first one that does. -/
private theorem failedGuards_sound {k : Ctx → Cert SState → Bool} :
    ∀ {gs : List Lit} {Γ : Ctx} {c : Cert SState}, Ctx.holds E Γ → ¬Ctx.holds E gs →
      Cert.failedGuards k gs Γ c = true → Then E k
  | [], _, _, _, hg, _ => (hg Ctx.holds_nil).elim
  | g :: gs, Γ, c, h, hg, hk => by
    cases c with
    | br c d =>
      simp only [Cert.failedGuards, Bool.and_eq_true] at hk
      by_cases hh : g.holds E
      · exact failedGuards_sound (Ctx.holds_cons.mpr ⟨hh, h⟩) (fun hs => hg (Ctx.holds_cons.mpr ⟨hh, hs⟩)) hk.2
      · exact ⟨_, _, Ctx.holds_cons.mpr ⟨(Lit.holds_not g).mpr hh, h⟩, hk.1⟩
    | _ => cases hk

/-- `st` is the joined state of `j`, whose guards hold. -/
private structure AtJoin (E : Env) (code : List UInt8) (j : Join SState) (st : State) : Prop where
  rel : Rel E code j.state.pc j.state.stack j.state.memory j.state.effects st
  guards : Ctx.holds E j.guards

private theorem arrive_sound (hE : E.Valid) {j : Join SState} {Γ : Ctx} {pc : Nat} {s : List T} {m : List Cell}
    {e : Effects} {c : Cert SState} {st : State} (h : Ctx.holds E Γ) (hr : Rel E code pc s m e st)
    (hk : Cert.joins.arrive j Γ ⟨pc, s, m, e⟩ c = true) : AtJoin E code j st := by
  simp only [Cert.joins, Bool.and_eq_true] at hk
  obtain ⟨hp, hm, he⟩ := SState.sameRest_eq hk.1
  dsimp only at hp hm he
  subst hp hm he
  obtain ⟨hs, Γ, c, h, hk⟩ := eqStack_sound hE h hk.2
  refine ⟨{ hr with stack := ?_, stackWords := fun t ht => ?_ }, allKnown_sound hE h hk⟩
  · have := congrArg (List.map toW) hs
    simp only [List.map_map] at this
    exact hr.stack.trans this
  · obtain ⟨u, hu, hut⟩ := List.mem_map.mp (hs ▸ List.mem_map_of_mem (f := fun t : T => t.den E) ht)
    have := hr.stackWords u hu
    unfold T.IsWord at this ⊢
    rwa [← hut]

/-! ## Whole frames -/

/-- What a run to the join `J` or to the end of the frame shows: within `n` steps `st` does one of the two. -/
private inductive Reaches (E : Env) (code : List UInt8) (J : Option (Join SState)) (stop : Stop (Cert SState) Bool)
    (n : Nat) (st : State) : Prop where
  | join {k j st'} (hJ : J = some j) (hn : k ≤ n) (hs : Steps code (jumpdests code) E.call k st st') (h : AtJoin E code j st')
  | ends {Γ s e c} (h : Ctx.holds E Γ) (he : Ends E code n st s e) (hk : stop Γ s e c = true)

private theorem Reaches.steps {J : Option (Join SState)} {stop : Stop (Cert SState) Bool} {n m k : Nat} {st st' : State}
    (hs : Steps code (jumpdests code) E.call m st st') (h : Reaches E code J stop n st') (hk : m + n ≤ k) :
    Reaches E code J stop k st := by
  cases h with
  | join hJ hn hs' h => exact .join hJ (by omega) (hs.trans hs') h
  | ends h he hc => exact .ends h (he.steps hs hk) hc

/-- `deeper` takes at most `D` steps from a branch to its join, or to the end of the frame. -/
private def DeeperSound (E : Env) (code : List UInt8) (D : Nat)
    (deeper : Join SState → (pc target next : Nat) → T → Next (Cert SState) Bool) : Prop :=
  ∀ {j start d next t Γ s m e c st}, AtBranch E code d next t Γ s m e st → deeper j start d next t Γ s m e c = true →
    Reaches E code (some j) (Cert.joins.leave j) (D + 1) st

private theorem runFuel_sound (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {deeper : Join SState → (pc target next : Nat) → T → Next (Cert SState) Bool} {D : Nat}
    (hD : DeeperSound E code D deeper) {stop : Stop (Cert SState) Bool} {J : Option (Join SState)} :
    ∀ (n : Nat) {pc : Nat} {st : State},
      Goes E code (runFuel (Cert.ops SState) N P Cert.joins deeper stop J n pc) pc st →
      Reaches E code J stop (n * (long + D)) st := by
  have hO := Cert.ops_sound SState hE
  intro n
  induction n with
  | zero => intro pc st ⟨Γ, s, m, e, c, h, _, hk⟩; exact (hO.fail h hk).elim
  | succ n ih =>
    intro pc st ⟨Γ, s, m, e, c, h, hr, hk⟩
    unfold runFuel at hk
    cases ha : arrived J pc s <;> rw [ha] at hk
    · dsimp only [cond_false] at hk
      split at hk
      next => exact (hO.fail (w := .exhausted) h hk).elim
      next b hb =>
        obtain ⟨hlong, look, hat, hl⟩ := hP.blocks hb
        have hn : (n + 1) * (long + D) = n * (long + D) + (long + D) := Nat.succ_mul ..
        cases runBlock_sound hE hN hP hl b hat ⟨Γ, s, m, e, c, h, hr, hk⟩ with
        | goto hk hs hg => exact (ih hg).steps hs (by omega)
        | stop h he hk => exact .ends h (he.steps (Steps.refl st) (by omega)) hk
        | branch hlt hs hb hk =>
          -- Without a join, the jump is one step.
          have plain {c} (hk : side _ P _ pc _ _ _ _ _ _ _ c = true) : Reaches E code J stop ((n + 1) * (long + D)) st :=
            let ⟨_, _, hj, hg⟩ := side_sound hE hP hb hk
            (ih hg).steps (hs.trans ((Steps.refl _).cons hj)) (by omega)
          dsimp only at hk
          split at hk
          next => exact plain hk
          next =>
            simp only [Cert.joins] at hk
            split at hk
            next j a b d =>
              simp only [Bool.and_eq_true] at hk
              obtain ⟨⟨hregion, hrest⟩, hfailed⟩ := hk
              cases hD hb hregion with
              | join hj hm hs' h' =>
                cases hj
                have hΓ := Ctx.holds_append.mpr ⟨Ctx.holds_reverse.mpr h'.guards, hb.holds⟩
                exact (ih ⟨_, _, _, _, _, hΓ, h'.rel, hrest⟩).steps (hs.trans hs') (by omega)
              | ends h' he hleave =>
                simp only [Cert.joins] at hleave
                split at hleave
                next =>
                  have hg : ¬Ctx.holds E j.guards := fun hg =>
                    let ⟨_, _, _, hf⟩ := Cert.withFacts_sound hE (Ctx.holds_append.mpr ⟨Ctx.holds_reverse.mpr hg, h'⟩) hleave
                    nomatch hf
                  obtain ⟨Γ', c', hΓ, hk⟩ := failedGuards_sound hb.holds hg hfailed
                  -- A revert drops its effects, so it ends the frame with any.
                  have ⟨f, hf, hh, _⟩ := he
                  exact .ends hΓ (Ends.steps hs ⟨f, hf, hh, fun _ h => nomatch h⟩ (by omega)) hk
                next => cases hleave
            next => exact plain hk
    · cases J with
      | none => cases ha
      | some j => exact .join rfl (Nat.zero_le _) (Steps.refl st) (arrive_sound hE h hr hk)

/-- The most steps that `runDepth` stands for. -/
def steps (long fuel : Nat) : Nat → Nat
  | 0 => fuel * long
  | d + 1 => fuel * (long + steps long fuel d)

private theorem runDepth_reaches (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {fuel : Nat} {stop : Option (Join SState) → Stop (Cert SState) Bool}
    (hstop : ∀ j, stop (some j) = fun Γ s e c => Cert.joins.leave j Γ s e c) :
    ∀ (depth : Nat) {J : Option (Join SState)} {pc : Nat} {st : State},
      Goes E code (runDepth (Cert.ops SState) N P Cert.joins fuel stop depth J pc) pc st →
      Reaches E code J (stop J) (steps long fuel depth) st := by
  intro depth
  induction depth with
  | zero =>
    intro J pc st hg
    exact runFuel_sound (D := 0) hE hN hP (fun hb hk => ((Cert.ops_sound SState hE).fail hb.holds hk).elim) fuel hg
  | succ d ih =>
    intro J pc st hg
    refine runFuel_sound hE hN hP (fun {j} _ _ _ _ _ _ _ _ _ _ hb hk => ?_) fuel hg
    obtain ⟨p, st', hj, hg⟩ := side_sound hE hP hb hk
    have := ih hg
    rw [hstop] at this
    exact this.steps ((Steps.refl _).cons hj) (by omega)

/-- If the check of a whole frame succeeds, the frame ends within a fixed number of steps, in a way that `stop`
accepts under facts that hold. -/
theorem runDepth_sound (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {fuel depth : Nat} {stop : Option (Join SState) → Stop (Cert SState) Bool} {c : Cert SState} {Γ : Ctx}
    -- A region that ends the frame checks this.
    (hstop : ∀ j, stop (some j) = fun Γ s e c => Cert.joins.leave j Γ s e c)
    (h : Ctx.holds E Γ)
    (hk : runDepth (Cert.ops SState) N P Cert.joins fuel stop depth none 0 Γ [] [] ⟨[], []⟩ c = true) :
    ∃ Γ' s e c', Ctx.holds E Γ' ∧ Ends E code (steps long fuel depth) (State.init E.σ) s e ∧
      stop none Γ' s e c' = true := by
  have hr : Rel E code 0 [] [] ⟨[], []⟩ (State.init E.σ) :=
    ⟨rfl, rfl, nofun, rfl, nofun, rfl, nofun, rfl⟩
  cases runDepth_reaches hE hN hP hstop depth ⟨Γ, [], [], _, c, h, hr, hk⟩ with
  | join hJ => cases hJ
  | ends h he hk => exact ⟨_, _, _, _, h, he, hk⟩

end BarchanVerify.Prove

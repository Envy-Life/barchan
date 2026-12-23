import BarchanVerify.Prove.Sound.Store

/-! # The specification on terms means the specification (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env} {C : Type} {O : Ops C Bool} {N : Names} {code : List UInt8}

/-! ## Words and truth values -/

private theorem After.imp {α : Type} {k : Ctx → α → C → Bool} {P Q : α → Prop} (h : After E k P) (hq : ∀ a, P a → Q a) :
    After E k Q :=
  let ⟨Γ, a, c, h, hp, hk⟩ := h
  ⟨Γ, a, c, h, hq a hp, hk⟩

private theorem After.pure {α : Type} {k : Ctx → α → C → Bool} {P : α → Prop} {Γ : Ctx} {a : α} {c : C}
    (h : Ctx.holds E Γ) (hk : k Γ a c = true) (hp : P a) : After E k P := ⟨Γ, a, c, h, hp, hk⟩

private theorem W_eq : (2 : Int) ^ 256 = W := by decide
private theorem A_eq : A = ((2 ^ 160 : Nat) : Int) := by decide

private theorem writesOk_nil : WritesOk E [] := fun _ h => nomatch h

private theorem isWord_iff {t : T} : isWord (t.den E) = true ↔ t.IsWord E := by
  simp only [isWord, T.IsWord, W_eq, Bool.and_eq_true, decide_eq_true_eq]

private theorem all_isWord {ts : List T} (h : ∀ t ∈ ts, t.IsWord E) : (ts.map (·.den E)).all isWord = true := by
  simp only [List.all_map, List.all_eq_true]
  exact fun t ht => isWord_iff.2 (h t ht)

private theorem den_num (n : Int) : (T.num n).den E = n := rfl
private theorem den_natT (n : Nat) : (natT n).den E = n := rfl

private theorem word_rootT (r : Nat) : (rootT r).word E = word r := by
  show BitVec.ofInt 256 ((r % 2 ^ 256 : Nat) : Int) = BitVec.ofInt 256 (r : Int)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod])

private theorem isWord_rootT (r : Nat) : (rootT r).IsWord E := by
  have h : r % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [← W_eq]
  exact Int.ofNat_lt.2 h

private theorem isWord_kec (hE : E.Valid) (a b : T) : (T.atom (.kec a b)).IsWord E := by
  unfold T.IsWord
  rw [T.den_atom]
  exact Env.op_word hE (k := 9) (by decide) _ _

private theorem word_kec (a b : T) : (T.atom (.kec a b)).word E = entrySlot E.call.keccak (b.word E) (a.word E) := by
  unfold T.word
  rw [T.den_atom]
  exact toW_ofW _

private theorem word_of_den {t : T} {n : Int} (h : t.den E = n) : t.word E = word n := by rw [← h]; rfl

private theorem truthy_iff {n : Int} : truthy n = true ↔ n ≠ 0 := by simp [truthy]

private theorem den_toBool (hE : E.Valid) (t : T) : (T.toBool t).den E = ofBool (truthy (t.den E)) := by
  rw [T.den_toBool hE]
  by_cases h : t.den E = 0 <;> simp [truthy, ofBool, h]

private theorem truth_truthy (hO : O.Sound E) (hE : E.Valid) {n : Nat} {Γ : Ctx} {t : T} {c : C} {k}
    (h : Ctx.holds E Γ) (hk : truth O n Γ t c k = true) : After E k fun v => truthy (t.den E) = v :=
  (truth_sound hO hE h hk).imp fun _ hv => Bool.eq_iff_iff.2 (truthy_iff.trans hv.symm)

private theorem isW_sound (hO : O.Sound E) (hE : E.Valid) {Γ : Ctx} {t : T} {c : C} {k}
    (h : Ctx.holds E Γ) (hk : Ex.sym.isW O Γ t c k = true) : t.IsWord E ∧ Then E k := by
  unfold Ex.sym.isW at hk
  cases hf : t.fits with
  | true => rw [hf] at hk; exact ⟨T.fits_sound hE hf, Γ, c, h, hk⟩
  | false =>
    rw [hf] at hk
    obtain ⟨h0, Γ, c, h, hk⟩ := hO.must h hk
    obtain ⟨h1, ht⟩ := hO.must h hk
    simp only [Lit.holds, T.den_sub, den_num] at h0 h1
    exact ⟨⟨h0, by omega⟩, ht⟩

/-! ## Expressions -/

private theorem den_getT (l : List T) (i : Nat) : (getT l i).den E = (l.map (·.den E)).getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons t l ih => cases i with
    | zero => rfl
    | succ i => simpa [getT] using ih i

private theorem read_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k}
    {key : T} {slot : Word} (h : Ctx.holds E Γ) (hr : MRel E code s ms) (hkey : key.IsWord E) (hs : key.word E = slot)
    (hk : readSlot O N key s.effects.writes Γ c k = true) : After E k fun t => t.den E = (ms.σ slot).toNat :=
  (readSlot_sound hO hE hN h hkey hr.writes hk).imp fun t ht => by
    rw [ht.1.den, ht.2, hs, hr.storage]; rfl

/-- What `Ex.sym_sound` says of one expression. -/
private abbrev ExSound (O : Ops C Bool) (N : Names) (E : Env) (s : MSym) (ms : MState) (x : Ex) : Prop :=
  ∀ {Γ : Ctx} {c : C} {k}, Ctx.holds E Γ → x.sym O N s Γ c k = true → After E k fun t => t.den E = x.eval E.call ms

private theorem both {a b : Ex} {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k : T → Ctx → T → C → Bool}
    (iha : ExSound O N E s ms a) (ihb : ExSound O N E s ms b) (h : Ctx.holds E Γ)
    (hk : (a.sym O N s Γ c fun Γ x c => b.sym O N s Γ c (k x)) = true) :
    ∃ Γ x y c, Ctx.holds E Γ ∧ x.den E = a.eval E.call ms ∧ y.den E = b.eval E.call ms ∧ k x Γ y c = true :=
  let ⟨_, x, _, h, hx, hk⟩ := iha h hk
  let ⟨Γ, y, c, h, hy, hk⟩ := ihb h hk
  ⟨Γ, x, y, c, h, hx, hy, hk⟩

theorem Ex.sym_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (x : Ex) {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k}
    (h : Ctx.holds E Γ) (hr : MRel E code s ms) (hk : x.sym O N s Γ c k = true) :
    After E k fun t => t.den E = x.eval E.call ms := by
  induction x generalizing Γ c k with
  | num n => exact .pure h hk rfl
  | var i => exact .pure h hk (by rw [den_getT, Ex.eval, hr.locals])
  | caller => exact .pure h hk (T.den_atom _)
  | self => exact .pure h hk (T.den_atom _)
  | get r => exact read_sound hO hE hN h hr (isWord_rootT r) (word_rootT r) hk
  | get1 r a iha =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := iha h hk
    exact read_sound hO hE hN h hr (isWord_kec hE _ _) (by rw [word_kec, word_rootT, word_of_den ha]) hk
  | get2 r a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact read_sound hO hE hN h hr (isWord_kec hE _ _)
      (by rw [word_kec, word_kec, word_rootT, word_of_den ha, word_of_den hb]) hk
  | add a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_add, ha, hb, Ex.eval])
  | sub a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_sub, ha, hb, Ex.eval])
  | mul a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_mkMul, ha, hb, Ex.eval])
  | div a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_mkDiv hE, ha, hb, Ex.eval])
  | mod a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_mkMod hE, ha, hb, Ex.eval])
  | lt a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_mkLt hE, ha, hb, Ex.eval]; simp [ofBool])
  | eq a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    exact .pure h hk (by rw [T.den_mkEq hE, ha, hb, Ex.eval]; simp [ofBool])
  | not a iha =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := iha h hk
    exact .pure h hk (by rw [T.den_mkIsz hE, ha, Ex.eval]; simp [ofBool, truthy])
  | and a b iha ihb =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := iha h hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [ha] at hv
    cases v with
    | false => exact .pure h hk (by rw [Ex.eval, hv]; rfl)
    | true =>
      obtain ⟨Γ, tb, c, h, hb, hk⟩ := ihb h hk
      exact .pure h hk (by rw [den_toBool hE, hb, Ex.eval, hv, Bool.true_and])
  | or a b iha ihb =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := iha h hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [ha] at hv
    cases v with
    | true => exact .pure h hk (by rw [Ex.eval, hv]; rfl)
    | false =>
      obtain ⟨Γ, tb, c, h, hb, hk⟩ := ihb h hk
      exact .pure h hk (by rw [den_toBool hE, hb, Ex.eval, hv, Bool.false_or])
  | ite q a b ihq iha ihb =>
    obtain ⟨Γ, tq, c, h, hq, hk⟩ := ihq h hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [hq] at hv
    cases v with
    | true => exact (iha h hk).imp fun t ht => by rw [ht, Ex.eval, hv]; rfl
    | false => exact (ihb h hk).imp fun t ht => by rw [ht, Ex.eval, hv]; rfl
  | band a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    obtain ⟨wa, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    obtain ⟨wb, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    exact (opAnd_sound hO hE h wa wb hk).imp fun t ht => by rw [ht, word_of_den ha, word_of_den hb]; rfl
  | bor a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    obtain ⟨wa, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    obtain ⟨wb, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    exact (opOr_sound hO hE h wa wb hk).imp fun t ht => by rw [ht, word_of_den ha, word_of_den hb]; rfl
  | bxor a b iha ihb =>
    obtain ⟨Γ, ta, tb, c, h, ha, hb, hk⟩ := both iha ihb h hk
    obtain ⟨wa, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    obtain ⟨wb, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    exact .pure h hk (by rw [T.den_mkXor hE wa wb, word_of_den ha, word_of_den hb]; rfl)

private theorem symList_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (es : List Ex) {s : MSym} {ms : MState}
    {Γ : Ctx} {c : C} {k} (h : Ctx.holds E Γ) (hr : MRel E code s ms) (hk : Ex.symList O N s es Γ c k = true) :
    After E k fun ts => es.map (·.eval E.call ms) = ts.map (·.den E) ∧ ∀ t ∈ ts, t.IsWord E := by
  induction es generalizing Γ c k with
  | nil => exact .pure h hk ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨Γ, t, c, h, ht, hk⟩ := e.sym_sound hO hE hN h hr hk
    obtain ⟨wt, Γ, c, h, hk⟩ := isW_sound hO hE h hk
    obtain ⟨Γ, ts, c, h, ⟨hts, wts⟩, hk⟩ := ih h hk
    exact .pure h hk ⟨by simp only [List.map_cons, ht, hts], List.forall_mem_cons.2 ⟨wt, wts⟩⟩

/-! ## Statements -/

private theorem symIterate_sound {f : Nat → MSym → Ctx → C → (Ctx → SFlow → C → Bool) → Bool} {g : Nat → MState → Flow}
    (hf : ∀ i {s ms Γ c k}, Ctx.holds E Γ → MRel E code s ms → f i s Γ c k = true →
      After E k fun o => FlowRel E code o (g i ms))
    (n i : Nat) {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k} (h : Ctx.holds E Γ) (hr : MRel E code s ms)
    (hk : symIterate f n i s Γ c k = true) : After E k fun o => FlowRel E code o (iterate g n i ms) := by
  induction n generalizing i s ms Γ c k with
  | zero => exact .pure h hk hr
  | succ n ih =>
    obtain ⟨Γ, o, c, h, ho, hk⟩ := hf i h hr hk
    rw [iterate]
    cases o <;> cases hg : g i ms <;> rw [hg] at ho <;> first | exact ho.elim | skip
    · exact ih (i + 1) h ho hk
    · exact .pure h hk ho
    · exact .pure h hk ho

private theorem put_sound (hO : O.Sound E) (hE : E.Valid) {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k}
    {key t : T} {slot : Word} {v : Int} (h : Ctx.holds E Γ) (hr : MRel E code s ms) (hkey : key.IsWord E)
    (hs : key.word E = slot) (ht : t.den E = v) (hk : s.put O key t Γ c k = true) :
    After E k fun o => FlowRel E code o (ms.put slot v) := by
  obtain ⟨wt, Γ, c, h, hk⟩ := isW_sound hO hE h hk
  subst hs ht
  refine .pure h hk ?_
  rw [MState.put, if_pos (isWord_iff.2 wt)]
  exact ⟨hr.locals, by rw [hr.storage]; rfl, List.forall_mem_cons.2 ⟨⟨hkey, wt⟩, hr.writes⟩, hr.logs⟩

private theorem MRel.set {s : MSym} {ms : MState} (hr : MRel E code s ms) (i : Nat) {t : T} {v : Int} (ht : t.den E = v) :
    MRel E code { s with locals := s.locals.set i t } { ms with locals := ms.locals.set i v } :=
  ⟨by simp only [hr.locals, List.map_set, ht], hr.storage, hr.writes, hr.logs⟩

private theorem map_word {es : List Int} {ts : List T} (h : es = ts.map (·.den E)) : es.map word = ts.map (·.word E) := by
  rw [h, List.map_map]; rfl

theorem St.sym_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (x : St) {s : MSym} {ms : MState} {Γ : Ctx} {c : C} {k}
    (h : Ctx.holds E Γ) (hr : MRel E code s ms) (hk : x.sym O N s Γ c k = true) :
    After E k fun f => FlowRel E code f (x.run E.call ms) := by
  induction x generalizing s ms Γ c k with
  | skip => exact .pure h hk hr
  | stop => exact .pure h hk hr
  | seq a b iha ihb =>
    obtain ⟨Γ, o, c, h, ho, hk⟩ := iha h hr hk
    rw [St.run]
    cases o <;> cases hg : a.run E.call ms <;> rw [hg] at ho <;> first | exact ho.elim | skip
    · exact ihb h ho hk
    · exact .pure h hk ho
    · exact .pure h hk ho
  | set i e =>
    obtain ⟨Γ, t, c, h, ht, hk⟩ := e.sym_sound hO hE hN h hr hk
    exact .pure h hk (hr.set i ht)
  | put r e =>
    obtain ⟨Γ, t, c, h, ht, hk⟩ := e.sym_sound hO hE hN h hr hk
    exact put_sound hO hE h hr (isWord_rootT r) (word_rootT r) ht hk
  | put1 r a e =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := a.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, t, c, h, ht, hk⟩ := e.sym_sound hO hE hN h hr hk
    exact put_sound hO hE h hr (isWord_kec hE _ _) (by rw [word_kec, word_rootT, word_of_den ha]) ht hk
  | put2 r a b e =>
    obtain ⟨Γ, ta, c, h, ha, hk⟩ := a.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, tb, c, h, hb, hk⟩ := b.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, t, c, h, ht, hk⟩ := e.sym_sound hO hE hN h hr hk
    exact put_sound hO hE h hr (isWord_kec hE _ _)
      (by rw [word_kec, word_kec, word_rootT, word_of_den ha, word_of_den hb]) ht hk
  | require q =>
    obtain ⟨Γ, tq, c, h, hq, hk⟩ := q.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [hq] at hv
    rw [St.run, hv]
    cases v with
    | true => exact .pure h hk hr
    | false => exact .pure h hk ⟨rfl, hr⟩
  | check n q =>
    obtain ⟨Γ, tq, c, h, hq, hk⟩ := q.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [hq] at hv
    rw [St.run, hv]
    cases v with
    | true => exact .pure h hk hr
    | false => exact .pure h hk ⟨rfl, hr⟩
  | emit ts ds =>
    obtain ⟨Γ, us, c, h, ⟨hu, wu⟩, hk⟩ := symList_sound hO hE hN ts h hr hk
    obtain ⟨Γ, vs, c, h, ⟨hv, wv⟩, hk⟩ := symList_sound hO hE hN ds h hr hk
    refine .pure h hk ?_
    simp only [St.run, hu, hv, all_isWord wu, all_isWord wv, Bool.and_self, if_true]
    refine ⟨hr.locals, hr.storage, hr.writes, ?_⟩
    simp only [logsOf, List.map_cons, List.reverse_cons, hr.logs, SLog.log, piecesOf, List.map_map]
    rfl
  | ite q a b iha ihb =>
    obtain ⟨Γ, tq, c, h, hq, hk⟩ := q.sym_sound hO hE hN h hr hk
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [hq] at hv
    rw [St.run, hv]
    cases v with
    | true => exact iha h hr hk
    | false => exact ihb h hr hk
  | loop i n body ih =>
    exact symIterate_sound (fun j _ _ _ _ _ h hr hk => ih h (hr.set i (den_natT j)) hk) n 0 h hr hk
  | ret es =>
    obtain ⟨Γ, ts, c, h, ⟨ht, wt⟩, hk⟩ := symList_sound hO hE hN es h hr hk
    refine .pure h hk ?_
    simp only [St.run, ht, all_isWord wt, if_true]
    exact ⟨map_word rfl, hr⟩

/-! ## Parameters and dispatch -/

private theorem toNat_word {t : T} (h : t.IsWord E) : t.den E = (t.word E).toNat := h.den

private theorem two_pow_cast (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := (Int.natCast_pow 2 n).symm

private theorem natBeq_eq (a b : Nat) : (a == b) = decide (a = b) := rfl

/-- A term that is one or zero as `p` says. -/
private theorem truthy_ite (p : Prop) [Decidable p] : truthy (if p then 1 else 0) = decide p := by
  by_cases h : p <;> simp [truthy, h]

private theorem symCanonical_sound (hE : E.Valid) {t : T} (ht : t.IsWord E) (ty : Ty) :
    truthy ((ty.symCanonical t).den E) = ty.canonical (t.word E).toNat := by
  have hd := toNat_word ht
  generalize (t.word E).toNat = n at hd
  cases ty with
  | uint b =>
    rw [Ty.symCanonical, T.den_mkLt hE, truthy_ite, den_num, hd, two_pow_cast, Ty.canonical]
    exact decide_eq_decide.2 Int.ofNat_lt
  | address =>
    rw [Ty.symCanonical, T.den_mkLt hE, truthy_ite, den_num, hd, A_eq, Ty.canonical]
    exact decide_eq_decide.2 Int.ofNat_lt
  | bool =>
    rw [Ty.symCanonical, T.den_mkLt hE, truthy_ite, den_num, hd, Ty.canonical]
    exact decide_eq_decide.2 (Int.ofNat_lt (m := 2))
  | enum k =>
    rw [Ty.symCanonical, T.den_mkLt hE, truthy_ite, den_natT, hd, Ty.canonical]
    exact decide_eq_decide.2 Int.ofNat_lt
  | bytes k =>
    have hp : 1 ≤ (2 : Int) ^ (256 - 8 * k) := by
      rw [two_pow_cast]; exact Int.ofNat_le.2 (Nat.two_pow_pos _)
    rw [Ty.symCanonical, T.den_mkIsz hE, T.den_mkModN hE t hp, truthy_ite, hd, two_pow_cast, Ty.canonical,
      ← Int.natCast_emod, natBeq_eq]
    exact decide_eq_decide.2 Int.natCast_eq_zero
  | int b =>
    simp only [Ty.symCanonical, den_toBool hE, T.den_add, T.den_sub, T.den_mkLt hE, den_num, hd, two_pow_cast, ← W_eq,
      Ty.canonical]
    generalize 2 ^ (b - 1) = p
    generalize 2 ^ 256 = w
    by_cases h1 : n < p <;> by_cases h2 : w - p ≤ n
    all_goals
      have h1' : ((n : Int) < p) = (n < p) := propext Int.ofNat_lt
      have h2' : ((n : Int) < w - p) = ¬(w - p ≤ n) := propext (by omega)
      simp [h1', h2', h1, h2, truthy, ofBool]

private theorem symParams_sound (hO : O.Sound E) (hE : E.Valid) (ps : List (T × Ty)) {Γ : Ctx} {c : C} {k}
    (h : Ctx.holds E Γ) (hp : ∀ p ∈ ps, p.1.IsWord E) (hk : symParams O ps Γ c k = true) :
    After E k fun v => (ps.all fun p => p.2.canonical (p.1.word E).toNat) = v := by
  induction ps generalizing Γ c k with
  | nil => exact .pure h hk rfl
  | cons p ps ih =>
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [symCanonical_sound hE (hp p (.head _))] at hv
    rw [List.all_cons, hv]
    cases v with
    | false => exact .pure h hk rfl
    | true => exact ih h (fun q hq => hp q (.tail _ hq)) hk

private theorem Entry.sym_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (e : Entry) (code : List UInt8)
    {args : List T} (ha : ∀ t ∈ args, t.IsWord E) {Γ : Ctx} {c : C} {k : Ctx → SOutcome → MSym → C → Bool}
    (h : Ctx.holds E Γ) (hk : e.sym O N args Γ c k = true) :
    ∃ Γ' o s c', Ctx.holds E Γ' ∧ WritesOk E s.effects.writes ∧
      e.exec E.call (args.map (·.word E)) E.σ = o.tx E code s ∧ k Γ' o s c' = true := by
  obtain ⟨Γ, v, c, h, hv, hk⟩ :=
    symParams_sound hO hE (args.zip e.params) h (fun p hp => ha _ (List.of_mem_zip hp).1) hk
  have hz : (((args.map (·.word E)).zip e.params).all fun (w, t) => t.canonical w.toNat) = v := by
    rw [List.zip_map_left, List.all_map]; exact hv
  rw [Entry.exec, hz]
  cases v with
  | false => exact ⟨Γ, .revert, _, c, h, writesOk_nil, rfl, hk⟩
  | true =>
    have hr : MRel E code ⟨args ++ List.replicate (e.locals - e.params.length) (.num 0), ⟨[], []⟩⟩
        { locals := (args.map (·.word E)).map (Int.ofNat ·.toNat) ++ List.replicate (e.locals - e.params.length) 0,
          σ := E.σ, logs := [] } := by
      refine ⟨?_, rfl, writesOk_nil, rfl⟩
      rw [List.map_append, List.map_replicate, List.map_map]
      exact congrArg (· ++ _) (List.map_congr_left fun t ht => (toNat_word (ha t ht)).symm)
    obtain ⟨Γ, o, c, h, ho, hk⟩ := e.body.sym_sound hO hE hN h hr hk
    simp only [if_true]
    generalize e.body.run E.call _ = f at ho
    cases o <;> cases f <;> first | exact ho.elim | skip
    · exact ⟨Γ, _, _, c, h, ho.writes, by simp [SOutcome.tx, ho.storage, ho.logs], hk⟩
    · exact ⟨Γ, _, _, c, h, ho.writes, by simp [SOutcome.tx, ho.storage, ho.logs], hk⟩
    · rename_i o s o' ms
      obtain ⟨hi, ho⟩ := ho
      refine ⟨Γ, o, s, c, h, ho.writes, ?_, hk⟩
      cases o <;> cases o' <;> first | exact hi.elim | skip
      · cases hi
        simp only [SOutcome.tx, ho.storage, ho.logs, List.map_map]
        rfl
      · cases hi; rfl
      · cases hi; rfl

private theorem den_selT : selT.den E = (((calldataload E.call.calldata 0).toNat / 2 ^ 224 : Nat) : Int) := by
  rw [selT, T.den_atom, Int.natCast_ediv, ← two_pow_cast]
  show (T.atom (.cd 0)).den E / _ = _
  rw [T.den_atom]
  rfl

private theorem symFind_sound (hO : O.Sound E) (hE : E.Valid) (es : List Entry) {Γ : Ctx} {c : C} {k}
    (h : Ctx.holds E Γ) (hk : symFind O es Γ c k = true) :
    After E k fun r => (es.find? fun e => (calldataload E.call.calldata 0).toNat / 2 ^ 224 == e.selector) = r := by
  induction es generalizing Γ c k with
  | nil => exact .pure h hk rfl
  | cons e es ih =>
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [T.den_mkEq hE, truthy_ite, den_selT, den_natT] at hv
    have hv : ((calldataload E.call.calldata 0).toNat / 2 ^ 224 == e.selector) = v := by
      rw [← hv, natBeq_eq]; exact decide_eq_decide.2 Int.ofNat_inj.symm
    rw [List.find?_cons, hv]
    cases v with
    | true => exact .pure h hk rfl
    | false => exact ih h hk

private theorem truthy_value : truthy ((T.atom .value).den E) = decide (E.call.value ≠ 0) := by
  rw [T.den_atom, Bool.eq_iff_iff, truthy_iff, decide_eq_true_iff]
  refine not_congr ⟨fun h => BitVec.eq_of_toNat_eq (Int.ofNat_inj.1 h), fun h => ?_⟩
  show ofW E.call.value = 0
  rw [h]; rfl

/-- What the specification says of a call, from its run on terms. -/
theorem symCall_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (m : Model) (code : List UInt8) {Γ : Ctx} {c : C}
    {k : Ctx → SOutcome → MSym → C → Bool} (h : Ctx.holds E Γ) (hk : m.symCall O N Γ c k = true) :
    ∃ Γ' o s c', Ctx.holds E Γ' ∧ WritesOk E s.effects.writes ∧ m.call E.call E.σ = o.tx E code s ∧ k Γ' o s c' = true := by
  obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
  rw [truthy_value] at hv
  rw [Model.call]
  cases v with
  | true => exact ⟨Γ, .revert, _, c, h, writesOk_nil, if_pos (of_decide_eq_true hv), hk⟩
  | false =>
    rw [if_neg (of_decide_eq_false hv)]
    obtain ⟨Γ, r, c, h, hf, hk⟩ := symFind_sound hO hE m.entries h hk
    rw [hf]
    cases r with
    | none => exact ⟨Γ, .revert, _, c, h, writesOk_nil, rfl, hk⟩
    | some e =>
      obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
      rw [T.den_mkLt hE, truthy_ite, T.den_atom, den_natT] at hv
      have hv : decide (E.call.calldata.length < 4 + 32 * e.params.length) = v := by
        rw [← hv]; exact decide_eq_decide.2 Int.ofNat_lt.symm
      cases v with
      | true => exact ⟨Γ, .revert, _, c, h, writesOk_nil, if_pos (of_decide_eq_true hv), hk⟩
      | false =>
        simp only [if_neg (of_decide_eq_false hv)]
        obtain ⟨Γ, o, s, c, h, hw, he, hk⟩ := e.sym_sound hO hE hN code (fun t ht => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
          unfold T.IsWord
          rw [T.den_atom]
          exact Env.op_word hE (k := 0) (by decide) _ _) h hk
        refine ⟨Γ, o, s, c, h, hw, ?_, hk⟩
        rw [← he, List.map_map]
        refine congrArg (e.exec E.call · E.σ) (List.map_congr_left fun i _ => ?_)
        show _ = toW ((T.atom (.cd (4 + 32 * i))).den E)
        rw [T.den_atom]
        exact (toW_ofW _).symm

theorem symCreate_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (hσ : E.σ = fun _ => 0) (m : Model)
    (code runtime : List UInt8) {Γ : Ctx} {c : C} {k : Ctx → SOutcome → MSym → C → Bool} (h : Ctx.holds E Γ)
    (hk : m.symCreate O N Γ c k = true) :
    ∃ Γ' o s c', Ctx.holds E Γ' ∧ WritesOk E s.effects.writes ∧
      m.create runtime E.call E.args = (o.tx E code s).withData runtime ∧ k Γ' o s c' = true := by
  obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
  rw [truthy_value] at hv
  rw [Model.create]
  cases v with
  | true => exact ⟨Γ, .revert, _, c, h, writesOk_nil, if_pos (of_decide_eq_true hv), hk⟩
  | false =>
    rw [if_neg (of_decide_eq_false hv)]
    obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_truthy hO hE h hk
    rw [T.den_mkLt hE, truthy_ite, T.den_atom, den_natT] at hv
    have hv : decide (E.args.length < 32 * m.init.params.length) = v := by
      rw [← hv]; exact decide_eq_decide.2 Int.ofNat_lt.symm
    cases v with
    | true => exact ⟨Γ, .revert, _, c, h, writesOk_nil, if_pos (of_decide_eq_true hv), hk⟩
    | false =>
      rw [if_neg (of_decide_eq_false hv)]
      obtain ⟨Γ, o, s, c, h, hw, he, hk⟩ := m.init.sym_sound hO hE hN code (fun t ht => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
        unfold T.IsWord
        rw [T.den_atom]
        exact Env.op_word hE (k := 6) (by decide) _ _) h hk
      refine ⟨Γ, o, s, c, h, hw, ?_, hk⟩
      have ha : ((List.range m.init.params.length).map fun i => T.atom (.arg i)).map (·.word E) =
          (List.range m.init.params.length).map fun i => calldataload E.args (32 * i) := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        show toW ((T.atom (.arg i)).den E) = _
        rw [T.den_atom]
        exact toW_ofW _
      rw [ha, hσ] at he
      rw [he]
      cases o <;> rfl

/-! ## A constructor's specification does not read calldata -/

private theorem Ex.eval_calldata (call : Call) (cd : List UInt8) (s : MState) (x : Ex) :
    x.eval { call with calldata := cd } s = x.eval call s := by
  induction x <;> simp only [Ex.eval, *]

private theorem iterate_congr {f g : Nat → MState → Flow} (h : ∀ i s, f i s = g i s) (n i : Nat) (s : MState) :
    iterate f n i s = iterate g n i s := by
  rw [show f = g from funext fun i => funext (h i)]

private theorem St.run_calldata (call : Call) (cd : List UInt8) (x : St) (s : MState) :
    x.run { call with calldata := cd } s = x.run call s := by
  induction x generalizing s with
  | loop i n body ih => exact iterate_congr (fun _ _ => ih _) n 0 s
  | _ => simp only [St.run, Ex.eval_calldata, *]

/-- A constructor's specification does not read calldata. -/
theorem Model.create_calldata (m : Model) (runtime : List UInt8) (call : Call) (cd args : List UInt8) :
    m.create runtime { call with calldata := cd } args = m.create runtime call args := by
  simp only [Model.create, Entry.exec, St.run_calldata]

end BarchanVerify.Prove

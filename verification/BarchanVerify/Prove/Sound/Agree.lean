import BarchanVerify.Prove.Sound.Store

/-! # Comparing outcomes, and the sums over all accounts (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env} {C : Type} {O : Ops C Bool} {N : Names} {code : List UInt8}

/-! ## Equal values, logs and storage -/

private theorem eqT_sound (hO : O.Sound E) (hE : E.Valid) {w : Why} {a b : T} {Γ : Ctx} {c : C} {k : Ctx → C → Bool}
    (h : Ctx.holds E Γ) (hk : eqT O w a b Γ c k = true) : a.den E = b.den E ∧ Then E k := by
  unfold eqT at hk
  cases hs : T.same a b <;> rw [hs] at hk
  · obtain ⟨Γ, d, c, h, hd, hk⟩ := evalBits_sound hO hE h hk
    obtain ⟨hl, ht⟩ := hO.must h hk
    have hl : d.den E = 0 := hl
    rw [hd, T.den_sub] at hl
    exact ⟨by omega, ht⟩
  · exact ⟨by rw [T.same_iff.1 hs], Γ, c, h, hk⟩

private theorem T.word_congr {a b : T} (h : a.den E = b.den E) : a.word E = b.word E := by
  unfold T.word; rw [h]

private theorem eqWords_sound (hO : O.Sound E) (hE : E.Valid) {w : Why} : ∀ {l r : List T} {Γ : Ctx} {c : C} {k : Ctx → C → Bool},
    Ctx.holds E Γ → eqWords O w l r Γ c k = true → l.map (·.word E) = r.map (·.word E) ∧ Then E k
  | [], [], Γ, c, _, h, hk => ⟨rfl, Γ, c, h, hk⟩
  | a :: l, b :: r, _, _, _, h, hk => by
    obtain ⟨hab, _, _, h, hk⟩ := eqT_sound hO hE h hk
    obtain ⟨hl, ht⟩ := eqWords_sound hO hE h hk
    exact ⟨by rw [List.map_cons, List.map_cons, hl, T.word_congr hab], ht⟩
  | [], _ :: _, _, _, _, h, hk => (hO.fail h hk).elim
  | _ :: _, [], _, _, _, h, hk => (hO.fail h hk).elim

private theorem piecesOf_cons (p : Piece) (l : List Piece) :
    piecesOf E code (p :: l) = p.bytes E code ++ piecesOf E code l := rfl

private theorem eqPieces_sound (hO : O.Sound E) (hE : E.Valid) {w : Why} {l r : List Piece} {Γ : Ctx} {c : C} {k : Ctx → C → Bool}
    (h : Ctx.holds E Γ) (hk : eqPieces O w l r Γ c k = true) : piecesOf E code l = piecesOf E code r ∧ Then E k := by
  fun_induction eqPieces O w l r Γ c k with
  | case1 Γ c k => exact ⟨rfl, Γ, c, h, hk⟩
  | case2 a l b r Γ c k ih =>
    obtain ⟨hab, Γ', c', h, hk⟩ := eqT_sound hO hE h hk
    obtain ⟨hl, ht⟩ := ih Γ' c' h hk
    exact ⟨by rw [piecesOf_cons, piecesOf_cons, hl]; simp only [Piece.bytes, T.word_congr hab], ht⟩
  | case3 a l b r Γ c k hab ih =>
    obtain ⟨hl, ht⟩ := ih h hk
    exact ⟨by rw [piecesOf_cons, piecesOf_cons, hl, Nat.eq_of_beq_eq_true hab], ht⟩
  | case4 => exact (hO.fail h hk).elim
  | case5 => exact (hO.fail h hk).elim

private theorem eqLogs_sound (hO : O.Sound E) (hE : E.Valid) {w : Why} : ∀ {l r : List SLog} {Γ : Ctx} {c : C} {k : Ctx → C → Bool},
    Ctx.holds E Γ → eqLogs O w l r Γ c k = true → l.map (·.log E code) = r.map (·.log E code) ∧ Then E k
  | [], [], Γ, c, _, h, hk => ⟨rfl, Γ, c, h, hk⟩
  | a :: l, b :: r, _, _, _, h, hk => by
    obtain ⟨ht, _, _, h, hk⟩ := eqWords_sound hO hE h hk
    obtain ⟨hd, _, _, h, hk⟩ := eqPieces_sound (code := code) hO hE h hk
    obtain ⟨hl, hk⟩ := eqLogs_sound hO hE h hk
    exact ⟨by rw [List.map_cons, List.map_cons, hl]; simp only [SLog.log, ht, hd], hk⟩
  | [], _ :: _, _, _, _, h, hk => (hO.fail h hk).elim
  | _ :: _, [], _, _, _, h, hk => (hO.fail h hk).elim

private theorem WritesOk.tail {p : T × T} {w : List (T × T)} (h : WritesOk E (p :: w)) : WritesOk E w :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Each listed slot reads the same after both lists of writes. -/
private theorem eqSlots_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {w : Why} {l r : List (T × T)}
    (hl : WritesOk E l) (hr : WritesOk E r) : ∀ {ws : List (T × T)} {Γ : Ctx} {c : C} {k : Ctx → C → Bool},
    WritesOk E ws → Ctx.holds E Γ → eqSlots O N w l r ws Γ c k = true →
      (∀ p ∈ ws, writeAll E l (p.1.word E) = writeAll E r (p.1.word E)) ∧ Then E k
  | [], Γ, c, _, _, h, hk => ⟨fun _ hp => (List.not_mem_nil hp).elim, Γ, c, h, hk⟩
  | (s, v) :: ws, _, _, _, hw, h, hk => by
    have hs := (hw _ List.mem_cons_self).1
    obtain ⟨_, a, _, h, ⟨_, ha⟩, hk⟩ := readSlot_sound hO hE hN h hs hl hk
    obtain ⟨_, b, _, h, ⟨_, hb⟩, hk⟩ := readSlot_sound hO hE hN h hs hr hk
    obtain ⟨hab, _, _, h, hk⟩ := eqT_sound hO hE h hk
    obtain ⟨hp, ht⟩ := eqSlots_sound hO hE hN hl hr hw.tail h hk
    refine ⟨fun p hm => ?_, ht⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [← ha, ← hb, T.word_congr hab]
    · exact hp p hm

/-- A slot that no write names keeps its first value. -/
private theorem writeAll_other {x : Word} : ∀ {w : List (T × T)}, (∀ p ∈ w, p.1.word E ≠ x) → writeAll E w x = E.σ x
  | [], _ => rfl
  | (s, v) :: w, h => by
    rw [writeAll, Storage.set_ne _ _ (h _ List.mem_cons_self).symm]
    exact writeAll_other fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem sameSlots_writeAll : ∀ {l r : List (T × T)}, sameSlots l r = true →
    (l.map (·.2)).map (·.word E) = (r.map (·.2)).map (·.word E) → writeAll E l = writeAll E r
  | [], [], _, _ => rfl
  | (s, v) :: l, (t, u) :: r, hs, hv => by
    simp only [sameSlots, Bool.and_eq_true] at hs
    simp only [List.map_cons, List.cons.injEq] at hv
    rw [writeAll, writeAll, sameSlots_writeAll hs.2 hv.2, T.same_iff.1 hs.1, hv.1]
  | [], _ :: _, hs, _ => nomatch hs
  | _ :: _, [], hs, _ => nomatch hs

private theorem eqWrites_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {w : Why} {l r : List (T × T)}
    {Γ : Ctx} {c : C} {k : Ctx → C → Bool} (h : Ctx.holds E Γ) (hl : WritesOk E l) (hr : WritesOk E r)
    (hk : eqWrites O N w l r Γ c k = true) : writeAll E l = writeAll E r ∧ Then E k := by
  unfold eqWrites at hk
  cases hs : sameSlots l r <;> rw [hs] at hk
  · have hw : WritesOk E (l ++ r) := fun p hp => (List.mem_append.1 hp).elim (hl p) (hr p)
    obtain ⟨hp, ht⟩ := eqSlots_sound hO hE hN hl hr hw h hk
    refine ⟨funext fun x => ?_, ht⟩
    by_cases hx : ∃ p ∈ l ++ r, p.1.word E = x
    · obtain ⟨p, hm, rfl⟩ := hx
      exact hp p hm
    · rw [writeAll_other fun p hm he => hx ⟨p, List.mem_append_left _ hm, he⟩,
        writeAll_other fun p hm he => hx ⟨p, List.mem_append_right _ hm, he⟩]
  · obtain ⟨hv, ht⟩ := eqWords_sound hO hE h hk
    exact ⟨sameSlots_writeAll hs hv, ht⟩

theorem eqEffects_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {a b : Effects} {Γ : Ctx} {c : C} {k : Ctx → C → Bool}
    (h : Ctx.holds E Γ) (ha : WritesOk E a.writes) (hb : WritesOk E b.writes) (hk : eqEffects O N a b Γ c k = true) :
    writeAll E a.writes = writeAll E b.writes ∧ logsOf E code a.logs = logsOf E code b.logs ∧ Then E k := by
  obtain ⟨hw, _, _, h, hk⟩ := eqWrites_sound hO hE hN h ha hb hk
  obtain ⟨hl, ht⟩ := eqLogs_sound (code := code) hO hE h hk
  exact ⟨hw, by rw [logsOf, logsOf, hl], ht⟩

/-! ## Sums over all addresses -/

private theorem sumTo_congr {f g : Nat → Int} : ∀ {n : Nat}, (∀ a < n, f a = g a) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, h n (Nat.lt_succ_self n), sumTo_congr fun a ha => h a (Nat.lt_succ_of_lt ha)]

/-- A sum changes by its one changed summand. -/
private theorem sumTo_update {f g : Nat → Int} {x : Nat} : ∀ {n : Nat}, x < n → (∀ a < n, a ≠ x → f a = g a) →
    sumTo f n = sumTo g n + (f x - g x)
  | n + 1, hx, h => by
    rw [sumTo, sumTo]
    by_cases hn : x = n
    · subst hn
      rw [sumTo_congr fun a ha => h a (Nat.lt_succ_of_lt ha) (Nat.ne_of_lt ha)]
      omega
    · rw [sumTo_update (by omega) fun a ha => h a (Nat.lt_succ_of_lt ha), h n (Nat.lt_succ_self n) (Ne.symm hn)]
      omega

private theorem W_eq_pow : W = ((2 ^ 256 : Nat) : Int) := by decide
private theorem A_eq_pow : A = ((2 ^ 160 : Nat) : Int) := by decide

private theorem ofW_word (r : Nat) : ofW (word r) = Int.ofNat (r % 2 ^ 256) := by
  show ofW (toW r) = _
  rw [ofW_toW, W_eq_pow]
  exact (Int.natCast_emod _ _).symm

private theorem toW_root (r : Nat) : toW (.ofNat (r % 2 ^ 256)) = word r := by
  rw [← ofW_word, toW_ofW]

/-- A numeral slot is a field's slot only if the numbers agree. -/
private theorem num_word_eq {a : Int} {r : Nat} (ha : (T.num a).IsWord E) :
    (T.num a).word E = word r ↔ a = .ofNat (r % 2 ^ 256) := by
  constructor
  · intro h
    have hd := ha.den
    rw [h, ofW_word] at hd
    exact hd
  · rintro rfl
    exact toW_root r

private theorem word_addr {a : Nat} (h : a < 2 ^ 160) : word a = (BitVec.ofNat 160 a).setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 256 := Nat.lt_trans h (by decide)
  have hw : (word a).toNat = a % 2 ^ 256 := Int.ofNat.inj (ofW_word a)
  rw [hw, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- An entry of a summed mapping, under an address. -/
private abbrev sumSlot (H : List UInt8 → Word) (r : Nat) (a : Nat) : Word := entrySlot H (word r) (word a)

/-- A write that is no entry of the mapping leaves its sum alone. -/
private theorem sum_set_other {H : List UInt8 → Word} {σ : Storage} {s v : Word} {r : Nat}
    (h : ∀ a < 2 ^ 160, sumSlot H r a ≠ s) : (Total.sum r).value H (σ.set s v) = (Total.sum r).value H σ :=
  sumTo_congr fun a ha => by rw [Storage.set_ne _ _ (h a ha)]

private theorem sum_set_entry {H : List UInt8 → Word} {keys roots : List Word} {σ : Storage} {v : Word} {r x : Nat}
    (hS : SeparateSum H keys roots (word r)) (hx : x < 2 ^ 160) (hk : word x ∈ keys) :
    (Total.sum r).value H (σ.set (sumSlot H r x) v) =
      (Total.sum r).value H σ + (ofW v - ofW (σ (sumSlot H r x))) := by
  have hu := sumTo_update (f := fun a => ((σ.set (sumSlot H r x) v (sumSlot H r a)).toNat : Int))
    (g := fun a => ((σ (sumSlot H r a)).toNat : Int)) hx fun a ha hne => by
      have hs : sumSlot H r a ≠ sumSlot H r x := by
        intro he
        rw [sumSlot, sumSlot, word_addr ha] at he
        have := congrArg BitVec.toNat (hS.distinct _ _ hk he)
        rw [word_addr hx, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        have : a = x := by omega
        exact hne this
      simp only [Storage.set_ne _ _ hs]
  simp only [Storage.set_eq] at hu
  exact hu

/-! ## The change of a total -/

/-- An inner mapping's slot is an entry, so it is no field's slot. -/
private theorem Names.parent_inner (hN : N.Sound E) {p : T} (h : N.parent p = true) (hp : ∀ q, p ≠ .num q) :
    p.word E ∉ N.roots.map toW := by
  unfold Names.parent at h
  split at h
  · exact absurd rfl (hp _)
  · rename_i c k r z
    simp only [Bool.and_eq_true, iEq_iff, hasT_iff, hasI_iff] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
    have hw : (T.lin 1 (.kec k (.num r)) (.num 0)).word E = entrySlot E.call.keccak (toW r) (k.word E) := by
      have hd : (T.lin 1 (.kec k (.num r)) (.num 0)).den E = ofW (hash2 E.call.keccak (toW (k.den E)) (toW r)) := by
        simp only [T.den, Env.op]; omega
      rw [T.word, hd, toW_ofW]; rfl
    rw [hw]
    exact hN.separate.apart _ (List.mem_map_of_mem hk) _ (.inl (List.mem_map_of_mem hr))
  · exact nomatch h

private theorem Names.entry_parent {s k p : T} (h : N.entry s = some (k, p)) : N.parent p = true := by
  unfold Names.entry at h
  split at h
  · rename_i c k' p' z
    cases hb : (iEq c 1 && iEq z 0 && hasT k' N.keys && N.parent p') <;> rw [hb] at h
    · exact nomatch h
    · simp only [Bool.and_eq_true] at hb
      cases h
      exact hb.2
  · exact nomatch h

/-- What is known of a total that an invariant names. -/
private structure Total.Ok (E : Env) (N : Names) (t : Total) : Prop where
  root : word (t.root : Nat) ∈ N.roots.map toW
  sum : ∀ r, t = .sum r → SeparateSum E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (word (r : Nat))

/-- The slot `s` belongs to no summand of the total. -/
private def Total.Avoids (E : Env) (s : Word) : Total → Prop
  | .field r => word (r : Nat) ≠ s
  | .sum r => ∀ a < 2 ^ 160, sumSlot E.call.keccak r a ≠ s

private theorem Total.Avoids.value {s v : Word} {σ : Storage} : ∀ {t : Total}, t.Avoids E s →
    t.value E.call.keccak (σ.set s v) = t.value E.call.keccak σ
  | .field r, h => by rw [Total.value, Total.value, Storage.set_ne _ _ h]
  | .sum _, h => sum_set_other h

/-- An entry that the assumption speaks about is outside every total but the sum of its own mapping. -/
private theorem Total.avoids_entry (hN : N.Sound E) {t : Total} (ht : t.Ok E N) {s x p : T} (he : N.entry s = some (x, p))
    (hp : ∀ r, t = .sum r → p.word E ≠ word r) : t.Avoids E (s.word E) := by
  obtain ⟨hx, _, _, _, hpar, hs⟩ := Names.entry_sound hN he
  have hx : x.word E ∈ N.keys.map (·.word E) := List.mem_map_of_mem hx
  rw [hs]
  cases t with
  | field r => exact fun h => hN.separate.apart _ hx _ hpar (h ▸ ht.root)
  | sum r =>
    intro a ha h
    rw [sumSlot, word_addr ha] at h
    exact hp r rfl ((ht.sum r rfl).other _ _ hx _ hpar h)

private theorem Total.delta_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {t : Total} (ht : t.Ok E N) :
    ∀ {w : List (T × T)} {Γ : Ctx} {c : C} {k : Ctx → T → C → Bool}, WritesOk E w → Ctx.holds E Γ →
      t.delta O N w Γ c k = true →
      After E k fun d => d.den E = t.value E.call.keccak (writeAll E w) - t.value E.call.keccak E.σ
  | [], Γ, c, _, _, h, hk => ⟨Γ, _, c, h, by simp only [T.den, writeAll]; omega, hk⟩
  | (s, v) :: w, _, _, k, hw, h, hk => by
    obtain ⟨hs, hv⟩ : s.IsWord E ∧ v.IsWord E := hw _ List.mem_cons_self
    obtain ⟨Γ, d, c, h, hd, hk⟩ := Total.delta_sound hO hE hN ht hw.tail h hk
    -- A write outside the total, and one to a summand.
    have skip : ∀ {Γ c}, Ctx.holds E Γ → t.Avoids E (s.word E) → k Γ d c = true →
        After E k fun d => d.den E = t.value E.call.keccak (writeAll E ((s, v) :: w)) - t.value E.call.keccak E.σ :=
      fun {Γ c} h ha hk => ⟨Γ, d, c, h, by rw [writeAll, ha.value]; exact hd, hk⟩
    have step : ∀ {Γ c}, Ctx.holds E Γ →
        (∀ (σ : Storage), t.value E.call.keccak (σ.set (s.word E) (v.word E)) =
          t.value E.call.keccak σ + (ofW (v.word E) - ofW (σ (s.word E)))) →
        readSlot O N s w Γ c (fun Γ old c => k Γ (T.add (T.sub v old) d) c) = true →
        After E k fun d => d.den E = t.value E.call.keccak (writeAll E ((s, v) :: w)) - t.value E.call.keccak E.σ := by
      intro Γ c h hu hk
      obtain ⟨Γ, old, c, h, ⟨ho, hr⟩, hk⟩ := readSlot_sound hO hE hN h hs hw.tail hk
      refine ⟨Γ, _, c, h, ?_, hk⟩
      show (T.add (T.sub v old) d).den E = _
      rw [T.den_add, T.den_sub, hd, writeAll, hu, ← hr, ← hv.den, ← ho.den]
      omega
    dsimp only at hk
    split at hk
    · rename_i a r _
      cases ha : iEq a (.ofNat (r % 2 ^ 256)) <;> rw [ha] at hk
      · refine skip h (fun he => ?_) hk
        rw [iEq_iff.2 ((num_word_eq hs).1 he.symm)] at ha
        exact nomatch ha
      · refine step h (fun σ => ?_) hk
        rw [(num_word_eq hs).2 (iEq_iff.1 ha), Total.value, Total.value, Storage.set_eq]
        simp only [ofW, Int.ofNat_eq_natCast]; omega
    · rename_i a r _
      cases ha : hasI a N.roots <;> rw [ha] at hk
      · exact (hO.fail h hk).elim
      · refine skip h (fun b hb he => ?_) hk
        rw [sumSlot, word_addr hb] at he
        exact (ht.sum r rfl).apart _ (by rw [he]; exact List.mem_map_of_mem (hasI_iff.1 ha))
    · split at hk
      · rename_i x p he
        obtain ⟨hxm, hxw, hpw, _, _, hsw⟩ := Names.entry_sound hN he
        split at hk
        · rename_i q r _ _ _ _
          cases hq : iEq q (.ofNat (r % 2 ^ 256)) <;> rw [hq] at hk
          · refine skip h (Total.avoids_entry hN ht he fun r' hr' hp => ?_) hk
            cases hr'
            rw [iEq_iff.2 ((num_word_eq hpw).1 hp)] at hq
            exact nomatch hq
          · obtain ⟨hx, Γ, c, h, hk⟩ := hO.must h hk
            have hx : 0 ≤ (T.sub (.num (A - 1)) x).den E := hx
            rw [T.den_sub, T.den, A_eq_pow] at hx
            obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hxw.1
            rw [hn] at hx
            have hn' : n < 2 ^ 160 := by omega
            have hsn : s.word E = sumSlot E.call.keccak r n := by
              rw [hsw, (num_word_eq hpw).2 (iEq_iff.1 hq), T.word, hn]; rfl
            refine step h (fun σ => ?_) hk
            rw [hsn]
            exact sum_set_entry (ht.sum r rfl) hn' (by
              have := List.mem_map_of_mem (f := (·.word E)) hxm
              rwa [show x.word E = word (n : Int) by rw [T.word, hn]; rfl] at this)
        · rename_i hne
          refine skip h (Total.avoids_entry hN ht he fun r hr hp => ?_) hk
          subst hr
          exact Names.parent_inner hN (Names.entry_parent he) (fun q hq => hne q r hq rfl) (hp ▸ ht.root)
      · exact (hO.fail h hk).elim

/-! ## The invariants -/

private theorem sumDelta_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {w : List (T × T)} (hw : WritesOk E w) :
    ∀ {ts : List (Int × Total)} {Γ : Ctx} {c : C} {k : Ctx → T → C → Bool},
      (∀ n r, (n, Total.sum r) ∈ ts →
        SeparateSum E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (word (r : Nat))) →
      Ctx.holds E Γ → sumDelta O N w ts Γ c k = true →
      After E k fun d => d.den E = Inv.value E.call.keccak (writeAll E w) ⟨"", ts⟩ - Inv.value E.call.keccak E.σ ⟨"", ts⟩
  | [], Γ, c, _, _, h, hk => ⟨Γ, _, c, h, rfl, hk⟩
  | (n, t) :: ts, _, _, _, hS, h, hk => by
    unfold sumDelta at hk
    cases hr : hasI (.ofNat (t.root % 2 ^ 256)) N.roots <;> rw [hr] at hk
    · exact (hO.fail h hk).elim
    · have ht : t.Ok E N := ⟨toW_root t.root ▸ List.mem_map_of_mem (hasI_iff.1 hr),
        fun r hr => hS n r (hr ▸ List.mem_cons_self)⟩
      obtain ⟨_, d, _, h, hd, hk⟩ := Total.delta_sound hO hE hN ht hw h hk
      obtain ⟨Γ, e, c, h, he, hk⟩ := sumDelta_sound hO hE hN hw (fun n r hm => hS n r (List.mem_cons_of_mem _ hm)) h hk
      refine ⟨Γ, _, c, h, ?_, hk⟩
      show (T.axpy n d e).den E = _
      rw [T.den_axpy, hd, he, Int.mul_sub]
      simp only [Inv.value, List.foldr_cons]
      omega

/-- The symbolic change of each invariant is its change, over all `2¹⁶⁰` addresses. -/
theorem keepAll_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {invs : List Inv}
    (hS : ∀ i ∈ invs, ∀ n r, (n, Total.sum r) ∈ i.terms →
      SeparateSum E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (word (r : Nat)))
    {w : List (T × T)} {Γ : Ctx} {c : C} {k : Ctx → C → Bool} (h : Ctx.holds E Γ) (hw : WritesOk E w)
    (hk : keepAll O N w invs Γ c k = true) :
    (∀ i ∈ invs, i.value E.call.keccak (writeAll E w) = i.value E.call.keccak E.σ) ∧ Then E k := by
  induction invs generalizing Γ c with
  | nil => exact ⟨fun _ hi => (List.not_mem_nil hi).elim, Γ, c, h, hk⟩
  | cons i is ih =>
    obtain ⟨_, d, _, h, hd, hk⟩ := sumDelta_sound hO hE hN hw (hS i List.mem_cons_self) h hk
    obtain ⟨h0, _, _, h, hk⟩ := eqT_sound hO hE h hk
    obtain ⟨hi, ht⟩ := ih (fun j hj => hS j (List.mem_cons_of_mem _ hj)) h hk
    refine ⟨fun j hj => ?_, ht⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [hd] at h0
      exact Int.eq_of_sub_eq_zero h0
    · exact hi j hj

/-! ## Whole outcomes -/

private theorem Piece.same_eq : ∀ {a b : Piece}, Piece.same a b = true → a = b
  | .word _, .word _, h => by rw [T.same_iff.1 h]
  | .byte _, .byte _, h => by rw [Nat.eq_of_beq_eq_true h]
  | .code .., .code .., h => by
    simp only [Piece.same, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  | .word _, .byte _, h | .word _, .code .., h | .byte _, .word _, h | .byte _, .code .., h
  | .code .., .word _, h | .code .., .byte _, h => nomatch h

private theorem samePieces_eq : ∀ {l r : List Piece}, sameList Piece.same l r = true → l = r
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [sameList, Bool.and_eq_true] at h
    rw [Piece.same_eq h.1, samePieces_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem piecesOf_words (ts : List T) :
    piecesOf E code (ts.map .word) = (ts.map fun t => toBytes (t.word E)).flatten := by
  rw [piecesOf, List.map_map]; rfl

private theorem piecesOf_panic (n : Nat) :
    piecesOf E code [.byte 0x4e, .byte 0x48, .byte 0x7b, .byte 0x71, .word (natT n)] = panicData n := by
  have hw : (natT n).word E = BitVec.ofNat 256 n := BitVec.ofInt_natCast 256 n
  simp only [piecesOf, List.map_cons, List.map_nil, Piece.bytes, hw, panicData, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rfl

/-- An accepted comparison makes the two outcomes one transaction, and a committed one keeps the invariants. -/
theorem agree_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) {invs : List Inv}
    (hS : ∀ i ∈ invs, ∀ n r, (n, Total.sum r) ∈ i.terms →
      SeparateSum E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW) (word (r : Nat)))
    {runtime : Option (List Piece)} {e : Ending} {s : Effects} {o : SOutcome} {ms : MSym} {Γ : Ctx} {c : C} {k : Ctx → C → Bool}
    (h : Ctx.holds E Γ) (hs : ∀ d, e = .ret d → WritesOk E s.writes) (hw : WritesOk E ms.effects.writes)
    (hk : agree O N invs runtime e s o ms Γ c k = true) :
    (e.tx E code s = match runtime with
      | none => o.tx E code ms
      | some p => (o.tx E code ms).withData (piecesOf E code p)) ∧
    ∀ i ∈ invs, i.value E.call.keccak ((o.tx E code ms).post E.σ) = i.value E.call.keccak E.σ := by
  cases e with
  | ret d =>
    cases o with
    | ret ws =>
      have same : ∀ {Γ c}, Ctx.holds E Γ → eqEffects O N s ms.effects Γ c
          (fun Γ c => keepAll O N ms.effects.writes invs Γ c k) = true →
          writeAll E s.writes = writeAll E ms.effects.writes ∧ logsOf E code s.logs = logsOf E code ms.effects.logs ∧
          ∀ i ∈ invs, i.value E.call.keccak (writeAll E ms.effects.writes) = i.value E.call.keccak E.σ := by
        intro Γ c h hk
        obtain ⟨hσ, hl, _, _, h, hk⟩ := eqEffects_sound (code := code) hO hE hN h (hs d rfl) hw hk
        exact ⟨hσ, hl, (keepAll_sound hO hE hN hS h hw hk).1⟩
      cases runtime with
      | some p =>
        simp only [agree] at hk
        cases hp : sameList Piece.same d p <;> rw [hp] at hk
        · exact (hO.fail h hk).elim
        · obtain ⟨hσ, hl, hi⟩ := same h hk
          exact ⟨by simp only [Ending.tx, SOutcome.tx, Tx.withData, hσ, hl, samePieces_eq hp], hi⟩
      | none =>
        obtain ⟨hd, _, _, h, hk⟩ := eqPieces_sound (code := code) hO hE h hk
        obtain ⟨hσ, hl, hi⟩ := same h hk
        exact ⟨by simp only [Ending.tx, SOutcome.tx, hσ, hl, hd, piecesOf_words], hi⟩
    | revert => exact (hO.fail h hk).elim
    | panic n => exact (hO.fail h hk).elim
  | revert d =>
    cases o with
    | ret ws => exact (hO.fail h hk).elim
    | revert =>
      cases d with
      | nil => exact ⟨by cases runtime <;> rfl, fun _ _ => rfl⟩
      | cons => exact (hO.fail h hk).elim
    | panic n =>
      obtain ⟨hd, _⟩ := eqPieces_sound (code := code) hO hE h hk
      rw [piecesOf_panic] at hd
      exact ⟨by cases runtime <;> simp only [Ending.tx, SOutcome.tx, Tx.withData, hd], fun _ _ => rfl⟩

end BarchanVerify.Prove

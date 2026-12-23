import BarchanVerify.Prove.Sound.Store
import BarchanVerify.Prove.Sound.ExecArith

/-! # One instruction (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env} {C : Type} {O : Ops C Bool} {N : Names} {P : Code} {code : List UInt8} {long : Nat}

/-- `k` accepts a symbolic state at `pc` that stands for `st`, under facts that hold. -/
def Goes (E : Env) (code : List UInt8) (k : Next C Bool) (pc : Nat) (st : State) : Prop :=
  ∃ Γ s m e c, Ctx.holds E Γ ∧ Rel E code pc s m e st ∧ k Γ s m e c = true

/-! ## States and results -/

/-- The machine state that a symbolic one stands for. -/
private def stateOf (E : Env) (code : List UInt8) (pc : Nat) (s : List T) (m : List Cell) (e : Effects) : State :=
  ⟨pc, s.map (·.word E), memOf E code m, writeAll E e.writes, logsOf E code e.logs⟩

/-- Every word that a symbolic state holds is one. -/
private structure Fine (E : Env) (s : List T) (m : List Cell) (e : Effects) : Prop where
  stack : ∀ t ∈ s, t.IsWord E
  memory : ∀ c ∈ m, c.Words E
  writes : WritesOk E e.writes

private theorem Rel.eq {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {st : State}
    (h : Rel E code pc s m e st) : st = stateOf E code pc s m e := by
  obtain ⟨h1, h2, _, h3, _, h4, _, h5⟩ := h
  cases st; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

private theorem Rel.fine {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {st : State}
    (h : Rel E code pc s m e st) : Fine E s m e := ⟨h.stackWords, h.memoryWords, h.writes⟩

/-- The instruction goes on to `pc`, in a state that `k` accepts. -/
private def Good (E : Env) (code : List UInt8) (k : Next C Bool) (pc : Nat) (r : State ⊕ Halt) : Prop :=
  ∃ st, r = .inl st ∧ Goes E code k pc st

private theorem good {k : Next C Bool} {pc : Nat} {Γ : Ctx} {s : List T} {m : List Cell} {e : Effects} {c : C}
    (h : Ctx.holds E Γ) (f : Fine E s m e) (hk : k Γ s m e c = true) :
    Good E code k pc (.inl (stateOf E code pc s m e)) :=
  ⟨_, rfl, Γ, s, m, e, c, h, ⟨rfl, rfl, f.stack, rfl, f.memory, rfl, f.writes, rfl⟩, hk⟩

/-! ## Terms that stand for a word -/

private theorem isWord_of {t : T} {w : Word} (h : t.den E = ofW w) : t.IsWord E :=
  ⟨h ▸ ExecArith.ofW_nonneg w, h ▸ ExecArith.ofW_lt w⟩

private theorem word_of {t : T} {w : Word} (h : t.den E = ofW w) : t.word E = w := by
  rw [T.word, h, toW_ofW]

private theorem num_toNat {n : Nat} (h : (T.num (.ofNat n)).IsWord E) : ((T.num (.ofNat n)).word E).toNat = n :=
  (Int.ofNat.inj h.den).symm

private theorem den_atomOp (k : Nat) (a b : T) : (T.atom (.op k a b)).den E = E.op k (a.den E) (b.den E) := by
  rw [T.den_atom]; rfl

private theorem Fine.tail {a : T} {s : List T} {m : List Cell} {e : Effects} (f : Fine E (a :: s) m e) : Fine E s m e :=
  ⟨fun t h => f.stack t (.tail _ h), f.memory, f.writes⟩

private theorem Fine.head {a : T} {s : List T} {m : List Cell} {e : Effects} (f : Fine E (a :: s) m e) : a.IsWord E :=
  f.stack a (.head _)

private theorem Fine.cons {a : T} {s : List T} {m : List Cell} {e : Effects} (f : Fine E s m e) (h : a.IsWord E) :
    Fine E (a :: s) m e :=
  ⟨fun t ht => by cases ht with
    | head => exact h
    | tail _ ht => exact f.stack t ht, f.memory, f.writes⟩

private theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]
private theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-! ## One lemma for each helper in `X` -/

section
variable {Γ : Ctx} {pc : Nat} {s r : List T} {m : List Cell} {e : Effects} {c : C} {k : Next C Bool} {D : List Nat}

/-- The state after an instruction that leaves `w` on the stack. -/
private abbrev pushed (E : Env) (code : List UInt8) (pc : Nat) (r : List T) (m : List Cell) (e : Effects) (w : Word) :
    State ⊕ Halt :=
  .inl ⟨pc + 1, w :: r.map (·.word E), memOf E code m, writeAll E e.writes, logsOf E code e.logs⟩

private theorem push_good (h : Ctx.holds E Γ) (f : Fine E r m e) {t : T} {w : Word} (ht : t.den E = ofW w)
    (hk : X.push m e k r Γ t c = true) : Good E code k (pc + 1) (pushed E code pc r m e w) := by
  have := good (code := code) (pc := pc + 1) h (f.cons (isWord_of ht)) hk
  rwa [stateOf, List.map_cons, word_of ht] at this

private theorem word_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E r m e) {t : T} {w : Word}
    (ht : t.den E % W = ofW w) (hk : X.word O Γ m e c k r t = true) :
    Good E code k (pc + 1) (pushed E code pc r m e w) := by
  obtain ⟨Γ', u, c', h', hu, hk'⟩ := hO.word h hk
  exact push_good h' f (hu.trans ht) hk'

private theorem fresh_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {t : T} {w : Word}
    (ht : t.den E = ofW w) (hk : X.fresh O Γ pc s m e c k t = true) :
    Good E code k (pc + 1) (Evm.exec.pushed (stateOf E code pc s m e) w) := by
  unfold X.fresh at hk
  cases hl : Nat.blt s.length 1024 <;> rw [hl] at hk
  · exact (hO.fail h hk).elim
  · have hl' : (stateOf E code pc s m e).stack.length < 1024 := by
      simpa [stateOf] using hl
    rw [Evm.exec.pushed, if_pos hl']
    exact push_good h f ht hk

private theorem two_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {F : T → T → T} {g : Word → Word → Word}
    (hF : ∀ {a b : T}, a.IsWord E → b.IsWord E → (F a b).den E = ofW (g (a.word E) (b.word E)))
    (hk : X.two O Γ pc s m e c k F = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) g) := by
  unfold X.two at hk
  split at hk
  · exact push_good h f.tail.tail (hF f.head f.tail.head) hk
  · exact (hO.fail h hk).elim

private theorem ask_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    {F : Ctx → T → T → C → (Ctx → T → C → Bool) → Bool} {g : Word → Word → Word}
    (hF : ∀ {Γ : Ctx} {a b : T} {c : C} {k}, Ctx.holds E Γ → a.IsWord E → b.IsWord E → F Γ a b c k = true →
      After E k fun t => t.den E = ofW (g (a.word E) (b.word E)))
    (hk : X.ask O Γ pc s m e c k F = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) g) := by
  unfold X.ask at hk
  split at hk
  · obtain ⟨Γ', t, c', h', ht, hk'⟩ := hF h f.head f.tail.head hk
    exact push_good h' f.tail.tail ht hk'
  · exact (hO.fail h hk).elim

private theorem wrap_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {F : T → T → T} {g : Word → Word → Word}
    (hF : ∀ {a b : T}, a.IsWord E → b.IsWord E → (F a b).den E % W = ofW (g (a.word E) (b.word E)))
    (hk : X.wrap O Γ pc s m e c k F = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) g) := by
  unfold X.wrap at hk
  split at hk
  · exact word_good hO h f.tail.tail (hF f.head f.tail.head) hk
  · exact (hO.fail h hk).elim

/-- `A` is the dividend, and `w` the instruction's result. -/
private theorem modulo_good (hO : O.Sound E) (hE : E.Valid) (h : Ctx.holds E Γ) (f : Fine E r m e) {a d : T} {w : Word}
    (hd : d.IsWord E) (h0 : d.word E = 0 → w = 0) (h1 : d.den E ≠ 0 → a.den E % d.den E = ofW w)
    (hk : X.modulo O Γ m e c k r a d = true) : Good E code k (pc + 1) (pushed E code pc r m e w) := by
  have hz : d.den E = 0 → (T.num 0).den E = ofW w := fun z => by
    rw [h0 (by rw [T.word, z]; rfl)]; rfl
  unfold X.modulo at hk
  split at hk
  · next n =>
    refine push_good h f ?_ hk
    cases hn : iLe 1 n
    · refine hz ?_
      have h2 : ¬1 ≤ n := fun h => by rw [iLe_iff.2 h] at hn; cases hn
      have h3 : 0 ≤ n := hd.1
      show n = 0
      omega
    · have h2 := iLe_iff.1 hn
      refine (T.den_mkModN hE a h2).trans (h1 ?_)
      show n ≠ 0
      omega
  · obtain ⟨Γ', z, c', h', hz', hk'⟩ := decideEq_sound hO hE h hk
    refine push_good h' f ?_ hk'
    cases z
    · exact (T.den_mkMod hE a _).trans (h1 fun z => nomatch hz'.2 z)
    · exact hz (hz'.1 rfl)

private theorem signedOp_good (hO : O.Sound E) (hE : E.Valid) (h : Ctx.holds E Γ) (f : Fine E s m e)
    {F : T → T → T} {sign : Bool → Bool → Bool} {G : Int → Int → Int} {g : Word → Word → Word}
    (hF : ∀ a b, (F a b).den E = G (a.den E) (b.den E)) (h0 : ∀ a, g a 0 = 0)
    (hG : ∀ (a : Word) {b : Word}, ofW b ≠ 0 → ∀ {x y : Bool}, (x = true ↔ ofW a < 2 ^ 255) →
      (y = true ↔ ofW b < 2 ^ 255) → ((bif sign x y then 1 else -1) *
        G (bif x then ofW a else W - ofW a) (bif y then ofW b else W - ofW b)) % W = ofW (g a b))
    (hk : X.signedOp O Γ pc s m e c k F sign = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) g) := by
  unfold X.signedOp at hk
  split at hk
  · next a b r =>
    have hlt : ∀ {t : T} {v : Bool}, t.IsWord E → (v = true ↔ (T.mkLt t (.num (2 ^ 255))).den E ≠ 0) →
        (v = true ↔ ofW (t.word E) < 2 ^ 255) := fun {t v} ht hv => by
      rw [hv, T.den_mkLt hE, ← ht.den]
      show (if t.den E < 2 ^ 255 then (1 : Int) else 0) ≠ 0 ↔ _
      split <;> simp_all
    show Good E code k (pc + 1) (pushed E code pc r m e (g (a.word E) (b.word E)))
    obtain ⟨Γ₁, z, c₁, h₁, hz, hk⟩ := decideEq_sound hO hE h hk
    cases z
    · obtain ⟨Γ₂, x, c₂, h₂, hx, hk⟩ := truth_sound hO hE h₁ hk
      obtain ⟨Γ₃, y, c₃, h₃, hy, hk⟩ := truth_sound hO hE h₂ hk
      refine word_good hO h₃ f.tail.tail ?_ hk
      have hb : ofW (b.word E) ≠ 0 := fun z => nomatch hz.2 (f.tail.head.den.trans z)
      rw [← hG _ hb (hlt f.head hx) (hlt f.tail.head hy), ← f.head.den, ← f.tail.head.den]
      congr 1
      cases sign x y <;> cases x <;> cases y <;> simp [hF, T.den]
    · have hb : b.word E = 0 := by rw [T.word, hz.1 rfl]; rfl
      rw [hb, h0]
      exact push_good h₁ f.tail.tail rfl hk
  · exact (hO.fail h hk).elim

/-- Instructions whose first operand is a numeral. -/
private theorem known_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {F : Nat → T → List T → Bool}
    {g : Word → Word → Word}
    (hF : ∀ {i : Word} {a : T} {r : List T}, a.IsWord E → Fine E r m e → F i.toNat a r = true →
      Good E code k (pc + 1) (pushed E code pc r m e (g i (a.word E))))
    (hk : X.known O Γ pc s c F = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) g) := by
  unfold X.known at hk
  split at hk
  · next n a r =>
    exact hF f.tail.head f.tail.tail ((num_toNat f.head).symm ▸ hk)
  · exact (hO.fail h hk).elim

private theorem one_le_pow (n : Nat) : 1 ≤ Int.ofNat (2 ^ n) := Int.ofNat_le.2 (Nat.two_pow_pos n)

private theorem den_signed (hE : E.Valid) {a : T} (ha : a.IsWord E) : a.signed.den E = (a.word E).toInt := by
  rw [← ExecArith.signed, T.signed, T.den_add, T.den_scale, T.den_sub, T.den_mkLt hE, ← ha.den]; rfl

private theorem den_slt (hE : E.Valid) {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) :
    (X.slt a b).den E = ofW (if (a.word E).slt (b.word E) then 1 else 0) := by
  rw [X.slt, T.den_mkLt hE, den_signed hE ha, den_signed hE hb, ExecArith.slt]

private theorem den_lt (hE : E.Valid) {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) :
    (T.mkLt a b).den E = ofW (if a.word E < b.word E then 1 else 0) := by
  rw [T.den_mkLt hE, ha.den, hb.den, ExecArith.lt]

private theorem shl_good (hO : O.Sound E) (h : Ctx.holds E Γ) {i : Word} {a : T} (ha : a.IsWord E) (f : Fine E r m e)
    (hk : X.shl O Γ m e c k i.toNat a r = true) :
    Good E code k (pc + 1) (pushed E code pc r m e (if i.toNat < 256 then a.word E <<< i.toNat else 0)) := by
  unfold X.shl at hk
  cases hi : Nat.blt i.toNat 256 <;> rw [hi] at hk
  · rw [if_neg fun h => by rw [blt_iff.2 h] at hi; cases hi]
    exact push_good h f rfl hk
  · rw [if_pos (blt_iff.1 hi)]
    refine word_good hO h f ?_ hk
    rw [T.den_scale, ha.den]
    exact ExecArith.shl _ _

private theorem shr_good (hE : E.Valid) (h : Ctx.holds E Γ) {i : Word} {a : T} (ha : a.IsWord E) (f : Fine E r m e)
    (hk : X.shr Γ m e c k i.toNat a r = true) :
    Good E code k (pc + 1) (pushed E code pc r m e (a.word E >>> i.toNat)) := by
  refine push_good h f ?_ hk
  cases hi : Nat.blt i.toNat 256
  · rw [ExecArith.shr_big _ (Nat.not_lt.1 fun h => by rw [blt_iff.2 h] at hi; cases hi)]; rfl
  · rw [cond_true, T.den_mkDivN hE _ (one_le_pow _), ha.den]
    exact ExecArith.shr _ _

private theorem sar_good (hO : O.Sound E) (hE : E.Valid) (h : Ctx.holds E Γ) {i : Word} {a : T} (ha : a.IsWord E)
    (f : Fine E r m e) (hk : X.sar O Γ m e c k i.toNat a r = true) :
    Good E code k (pc + 1) (pushed E code pc r m e (wsar i (a.word E))) := by
  refine word_good hO h f ?_ hk
  have hm : (bif Nat.ble i.toNat 255 then i.toNat else 255) = min i.toNat 255 := by
    cases hi : Nat.ble i.toNat 255
    · have : ¬i.toNat ≤ 255 := fun h => by rw [ble_iff.2 h] at hi; cases hi
      rw [cond_false]; omega
    · have := ble_iff.1 hi
      rw [cond_true]; omega
  rw [T.den_mkDivN hE _ (one_le_pow _), den_signed hE ha, hm]
  exact ExecArith.sar _ _

private theorem byte_good (hE : E.Valid) (h : Ctx.holds E Γ) {i : Word} {a : T} (ha : a.IsWord E) (f : Fine E r m e)
    (hk : X.byte Γ m e c k i.toNat a r = true) :
    Good E code k (pc + 1) (pushed E code pc r m e (wbyte i (a.word E))) := by
  refine push_good h f ?_ hk
  cases hi : Nat.blt i.toNat 32
  · rw [wbyte, if_neg fun h => by rw [blt_iff.2 h] at hi; cases hi]; rfl
  · rw [cond_true, T.den_mkModN hE _ (by decide), T.den_mkDivN hE _ (one_le_pow _), ha.den]
    exact ExecArith.byte _ (blt_iff.1 hi)

private theorem signextend_good (hE : E.Valid) (h : Ctx.holds E Γ) {i : Word} {a : T} (ha : a.IsWord E) (f : Fine E r m e)
    (hk : X.signextend Γ m e c k i.toNat a r = true) :
    Good E code k (pc + 1) (pushed E code pc r m e (wsignextend i (a.word E))) := by
  refine push_good h f ?_ hk
  cases hi : Nat.blt i.toNat 31
  · rw [wsignextend, if_neg fun h => by rw [blt_iff.2 h] at hi; cases hi]; exact ha.den
  · rw [cond_true, ← ExecArith.signextend (a.word E) (blt_iff.1 hi) rfl, ← ha.den, T.extend]
    simp only [T.den_add, T.den_scale, T.den_sub, T.den_mkLt hE, T.den_mkModN hE _ (one_le_pow _)]
    rfl

/-! ## Memory, storage and logs -/

private theorem keccak_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.keccak O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .keccak256) := by
  unfold X.keccak at hk
  split at hk
  · next o r =>
    split at hk
    · next a b ha hb =>
      obtain ⟨_, ha⟩ := memWord_sound (code := code) f.memory ha
      obtain ⟨_, hb⟩ := memWord_sound (code := code) f.memory hb
      show Good E code k (pc + 1) (pushed E code pc r m e (E.call.keccak (readMemory (memOf E code m) _ _)))
      refine push_good h f.tail.tail ?_ hk
      rw [num_toNat f.head, num_toNat f.tail.head, show 64 = 32 + 32 from rfl, readMemory_append, readMemory_word _ o,
        readMemory_word _ (o + 32), ha, hb, den_atomOp]
      rfl
    · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

private theorem ofBytes_zeros : ∀ n, ofBytes (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => ofBytes_zeros n

private theorem calldataload_good (hO : O.Sound E) (hP : CodeRel E P code long) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.calldataload O P Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .calldataload) := by
  unfold X.calldataload at hk
  split at hk
  · next o r =>
    show Good E code k (pc + 1) (pushed E code pc r m e (Evm.calldataload E.call.calldata _))
    refine push_good h f.tail ?_ hk
    rw [num_toNat f.head]
    cases hc : P.creation
    · exact den_atomOp ..
    · rw [(hP.creation hc).1]
      have : Evm.calldataload [] o = 0 := by
        have hz : ((List.range 32).map fun i => byteAt [] (o + i)) = List.replicate 32 0 := by
          simp [byteAt, List.map_const']
        rw [Evm.calldataload, hz, ofBytes_zeros]
      rw [this]; rfl
  · exact (hO.fail h hk).elim

/-- An instruction that writes only memory. -/
private theorem mem_good (h : Ctx.holds E Γ) (f : Fine E r m e) {m' : List Cell} {M : Memory}
    (hm : (∀ c ∈ m', c.Words E) ∧ memOf E code m' = M) (hk : k Γ r m' e c = true) :
    Good E code k (pc + 1) (.inl ⟨pc + 1, r.map (·.word E), M, writeAll E e.writes, logsOf E code e.logs⟩) :=
  hm.2 ▸ good h ⟨f.stack, hm.1, f.writes⟩ hk

private theorem codecopy_good (hO : O.Sound E) (hE : E.Valid) (hP : CodeRel E P code long) (h : Ctx.holds E Γ)
    (f : Fine E s m e) (hk : X.codecopy O P Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .codecopy) := by
  unfold X.codecopy at hk
  split at hk
  · next d o n r =>
    show Good E code k (pc + 1) (.inl ⟨pc + 1, r.map (·.word E), Evm.codecopy (memOf E code m) code _ _ _, _, _⟩)
    rw [num_toNat f.head, num_toNat f.tail.head, num_toNat f.tail.tail.head]
    have f' := f.tail.tail.tail
    cases h1 : Nat.ble (o + n) P.length <;> simp only [h1, cond_true, cond_false] at hk
    · cases h2 : P.creation && Nat.beq o P.length && Nat.beq (n % 32) 0 <;> simp only [h2, cond_true, cond_false] at hk
      · exact (hO.fail h hk).elim
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h2
        obtain ⟨⟨hc, rfl⟩, hn⟩ := h2
        obtain ⟨_, known, hcode, hl⟩ := hP.creation hc
        have := argWords_sound (n := n / 32) (dst := d) hE f.memory hcode
        rw [hl, show 32 * (n / 32) = n by omega] at this
        exact mem_good h f' this hk
    · split at hk
      · next w hw =>
        rw [cond_eq_ite] at hw
        split at hw
        · next hn =>
          cases Nat.eq_of_beq_eq_true hn
          obtain ⟨ht, hm⟩ := dataWord_sound (E := E) (m := m) (d := d) (hP.words hw)
          refine mem_good h f' ⟨fun c hc => ?_, hm⟩ hk
          cases hc with
          | head => exact ht
          | tail _ hc => exact f.memory c hc
        · cases hw
      · cases h2 : Nat.beq n 0 <;> simp only [h2, cond_true, cond_false] at hk
        · refine mem_good h f' ⟨fun c hc => ?_, rfl⟩ hk
          cases hc with
          | head => trivial
          | tail _ hc => exact f.memory c hc
        · rw [Nat.eq_of_beq_eq_true h2]
          exact mem_good h f' ⟨f.memory, funext fun a => (if_neg (by omega)).symm⟩ hk
  · exact (hO.fail h hk).elim

private theorem mload_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.mload O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .mload) := by
  unfold X.mload at hk
  split at hk
  · next o r =>
    split at hk
    · next t ht =>
      obtain ⟨hw, ht⟩ := memWord_sound (code := code) f.memory ht
      show Good E code k (pc + 1) (pushed E code pc r m e (ofBytes (readMemory (memOf E code m) _ 32)))
      rw [num_toNat f.head, ht]
      exact push_good h f.tail hw.den hk
    · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

private theorem sload_good (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.sload O N Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .sload) := by
  unfold X.sload at hk
  split at hk
  · next a r =>
    obtain ⟨Γ', t, c', h', ⟨hw, ht⟩, hk'⟩ := readSlot_sound hO hE hN h f.head f.writes hk
    show Good E code k (pc + 1) (pushed E code pc r m e (writeAll E e.writes (a.word E)))
    rw [← ht]
    exact push_good h' f.tail hw.den hk'
  · exact (hO.fail h hk).elim

private theorem sstore_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.sstore O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .sstore) := by
  unfold X.sstore at hk
  split at hk
  · refine good h ⟨f.tail.tail.stack, f.memory, fun p hp => ?_⟩ hk
    cases hp with
    | head => exact ⟨f.head, f.tail.head⟩
    | tail _ hp => exact f.writes p hp
  · exact (hO.fail h hk).elim

private theorem mstore_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.mstore O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .mstore) := by
  unfold X.mstore at hk
  split at hk
  · refine mem_good h f.tail.tail ⟨fun c hc => ?_, ?_⟩ hk
    · cases hc with
      | head => exact f.tail.head
      | tail _ hc => exact f.memory c hc
    · rw [num_toNat f.head]; rfl
  · exact (hO.fail h hk).elim

private theorem mcopy_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.mcopy O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) .mcopy) := by
  unfold X.mcopy at hk
  split at hk
  · next d o n r =>
    cases hn : Nat.beq (n % 32) 0 <;> simp only [hn, cond_true, cond_false] at hk
    · exact (hO.fail h hk).elim
    · split at hk
      · next w hw =>
        have := readWords_sound (code := code) f.memory hw
        have hn := Nat.eq_of_beq_eq_true hn
        rw [show 32 * (n / 32) = n by omega] at this
        refine mem_good h f.tail.tail.tail ⟨this.1, ?_⟩ hk
        rw [num_toNat f.head, num_toNat f.tail.head, num_toNat f.tail.tail.head]
        exact this.2
      · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

private theorem log_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {n : Nat}
    (hk : X.log O Γ pc s m e c k n = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) (.log n)) := by
  unfold X.log at hk
  split at hk
  · next o l r =>
    cases hn : Nat.ble n r.length <;> simp only [hn, cond_true, cond_false] at hk
    · exact (hO.fail h hk).elim
    · split at hk
      · next d hd =>
        have hd := readPieces_sound (code := code) f.memory hd
        have := good (code := code) (pc := pc + 1) (e := ⟨e.writes, ⟨r.take n, d⟩ :: e.logs⟩) h
          ⟨fun t ht => f.tail.tail.stack t (List.mem_of_mem_drop ht), f.memory, f.writes⟩ hk
        have hn : n ≤ (r.map (·.word E)).length := by rw [List.length_map]; exact ble_iff.1 hn
        show Good E code k (pc + 1) (if n ≤ (r.map (·.word E)).length then
          .inl ⟨pc + 1, (r.map (·.word E)).drop n, memOf E code m, writeAll E e.writes, logsOf E code e.logs ++
            [⟨E.call.address, (r.map (·.word E)).take n, readMemory (memOf E code m) _ _⟩]⟩ else _)
        rw [if_pos hn, num_toNat f.head, num_toNat f.tail.head, hd]
        simpa [stateOf, logsOf, SLog.log, List.map_take, List.map_drop] using this
      · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

/-! ## The stack -/

private theorem dup_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {n : Nat}
    (hk : X.dup O Γ pc s m e c k n = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) (.dup n)) := by
  unfold X.dup at hk
  split at hk
  · next a ha =>
    have hs : (stateOf E code pc s m e).stack[n - 1]? = some (a.word E) := by simp [stateOf, ha]
    rw [Evm.exec, hs]
    exact fresh_good hO h f (f.stack a (List.mem_of_getElem? ha)).den hk
  · exact (hO.fail h hk).elim

private theorem swap_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {n : Nat}
    (hk : X.swap O Γ pc s m e c k n = true) :
    Good E code k (pc + 1) (Evm.exec code D E.call (stateOf E code pc s m e) (.swap n)) := by
  unfold X.swap at hk
  split at hk
  · next a r =>
    split at hk
    · next b hb =>
      have hs : (stateOf E code pc (a :: r) m e).stack[n]? = some (b.word E) := by
        rw [stateOf, List.getElem?_map, hb]; rfl
      have f' : Fine E (b :: r.set (n - 1) a) m e := by
        refine Fine.cons ⟨fun t ht => ?_, f.memory, f.writes⟩ (f.stack b (List.mem_of_getElem? hb))
        cases List.mem_or_eq_of_mem_set ht with
        | inl ht => exact f.tail.stack t ht
        | inr ht => exact ht ▸ f.head
      have := good (code := code) (pc := pc + 1) h f' hk
      rw [stateOf, List.map_cons, List.map_set] at this
      rw [Evm.exec, hs]
      exact this
    · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

private theorem lit_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e) {n : Nat} {v : Word}
    (hk : X.lit O Γ pc s m e c k v = true) :
    Good E code k (pc + (n + 1)) (Evm.exec code D E.call (stateOf E code pc s m e) (.push n v)) := by
  unfold X.lit at hk
  cases hl : Nat.blt s.length 1024 <;> rw [hl] at hk
  · exact (hO.fail h hk).elim
  · have hl' : (stateOf E code pc s m e).stack.length < 1024 := by
      simpa [stateOf] using hl
    have ht : (T.num (ofW v)).den E = ofW v := rfl
    have := good (code := code) (pc := pc + (n + 1)) h (f.cons (isWord_of ht)) hk
    rw [stateOf, List.map_cons, word_of ht] at this
    rw [Evm.exec, if_pos hl', show (stateOf E code pc s m e).pc + 1 + n = pc + (n + 1) from by
      show pc + 1 + n = _; omega]
    exact this

private theorem exp_good (hO : O.Sound E) (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.exp O Γ pc s m e c k = true) :
    Good E code k (pc + 1) (Evm.exec.binary (stateOf E code pc s m e) wexp) := by
  unfold X.exp at hk
  split at hk
  · next a n r =>
    cases hn : Nat.ble n 256 <;> rw [hn] at hk
    · exact (hO.fail h hk).elim
    · refine push_good h f.tail.tail ?_ hk
      rw [← ExecArith.exp, num_toNat f.head, num_toNat f.tail.head]; rfl
  · exact (hO.fail h hk).elim

private theorem addr_den (a : Addr) : (a.toNat : Int) = ofW (a.setWidth 256) := by
  rw [ExecArith.ofW_def, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))]

end

/-- `exec_sound` for the state that the symbolic one stands for. -/
private theorem exec_good (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {Γ : Ctx} {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {i : Instr} {c : C} {k : Next C Bool} {D : List Nat}
    (h : Ctx.holds E Γ) (f : Fine E s m e) (hj : isJump i = false) (hk : exec O N P Γ pc s m e i c k = true) :
    Good E code k (pc + width i) (Evm.exec code D E.call (stateOf E code pc s m e) i) := by
  cases i with
  | jump => cases hj
  | jumpi => cases hj
  | stop | return_ | revert | calldatacopy | mstore8 | unsupported => exact (hO.fail h hk).elim
  | add => exact wrap_good hO h f (fun ha hb => by rw [T.den_add, ha.den, hb.den, ExecArith.add]) hk
  | mul => exact wrap_good hO h f (fun ha hb => by rw [T.den_mkMul, ha.den, hb.den, ExecArith.mul]) hk
  | sub => exact wrap_good hO h f (fun ha hb => by rw [T.den_sub, ha.den, hb.den, ExecArith.sub]) hk
  | div => exact two_good hO h f (fun ha hb => by rw [T.den_mkDiv hE, ha.den, hb.den, ExecArith.div]) hk
  | sdiv => exact signedOp_good hO hE h f (T.den_mkDiv hE) (fun _ => if_pos rfl) ExecArith.sdiv hk
  | smod => exact signedOp_good hO hE h f (T.den_mkMod hE) (fun _ => if_pos rfl) ExecArith.smod hk
  | mod =>
    replace hk : X.mod O Γ pc s m e c k = true := hk
    unfold X.mod at hk
    split at hk
    · have hd := f.tail.head
      exact modulo_good hO hE h f.tail.tail hd (fun z => if_pos z)
        (fun z => by rw [f.head.den, hd.den, ExecArith.mod _ (hd.den ▸ z)]) hk
    · exact (hO.fail h hk).elim
  | addmod =>
    replace hk : X.modOf O Γ pc s m e c k T.add = true := hk
    unfold X.modOf at hk
    split at hk
    · have hd := f.tail.tail.head
      exact modulo_good hO hE h f.tail.tail.tail hd (fun z => if_pos z)
        (fun z => by rw [T.den_add, f.head.den, f.tail.head.den, hd.den, ExecArith.addmod _ _ (hd.den ▸ z)]) hk
    · exact (hO.fail h hk).elim
  | mulmod =>
    replace hk : X.modOf O Γ pc s m e c k T.mkMul = true := hk
    unfold X.modOf at hk
    split at hk
    · have hd := f.tail.tail.head
      exact modulo_good hO hE h f.tail.tail.tail hd (fun z => if_pos z)
        (fun z => by rw [T.den_mkMul, f.head.den, f.tail.head.den, hd.den, ExecArith.mulmod _ _ (hd.den ▸ z)]) hk
    · exact (hO.fail h hk).elim
  | exp => exact exp_good hO h f hk
  | lt => exact two_good hO h f (den_lt hE) hk
  | gt => exact two_good hO h f (fun ha hb => den_lt hE hb ha) hk
  | slt => exact two_good hO h f (den_slt hE) hk
  | sgt => exact two_good hO h f (fun ha hb => den_slt hE hb ha) hk
  | eq => exact two_good hO h f (fun ha hb => by rw [T.den_mkEq hE, ha.den, hb.den, ExecArith.eq]) hk
  | iszero =>
    replace hk : X.one O Γ pc s m e c k T.mkIsz = true := hk
    unfold X.one at hk
    split at hk
    · exact push_good h f.tail (by rw [T.den_mkIsz hE, f.head.den, ExecArith.isz]) hk
    · exact (hO.fail h hk).elim
  | not_ =>
    replace hk : X.one O Γ pc s m e c k X.not = true := hk
    unfold X.one at hk
    split at hk
    · exact push_good h f.tail (by rw [X.not, T.den_sub, f.head.den, ← ExecArith.not]; rfl) hk
    · exact (hO.fail h hk).elim
  | and => exact ask_good hO h f (fun h ha hb hk => opAnd_sound hO hE h ha hb hk) hk
  | xor => exact two_good hO h f (T.den_mkXor hE) hk
  | or => exact ask_good hO h f (fun h ha hb hk => opOr_sound hO hE h ha hb hk) hk
  | shl => exact known_good hO h f (shl_good hO h) hk
  | shr => exact known_good hO h f (shr_good hE h) hk
  | sar => exact known_good hO h f (sar_good hO hE h) hk
  | byte => exact known_good hO h f (byte_good hE h) hk
  | signextend => exact known_good hO h f (signextend_good hE h) hk
  | keccak256 => exact keccak_good hO h f hk
  | address => exact fresh_good hO h f ((den_atomOp 3 _ _).trans (addr_den E.call.address)) hk
  | caller => exact fresh_good hO h f ((den_atomOp 2 _ _).trans (addr_den E.call.caller)) hk
  | origin => exact fresh_good hO h f ((den_atomOp 4 _ _).trans (addr_den E.call.origin)) hk
  | callvalue => exact fresh_good hO h f (den_atomOp ..) hk
  | calldataload => exact calldataload_good hO hP h f hk
  | calldatasize =>
    refine fresh_good hO h f ?_ hk
    cases hc : P.creation
    · exact (den_atomOp ..).trans (ExecArith.ofW_ofNat_lt hE.calldata).symm
    · rw [(hP.creation hc).1]; rfl
  | codesize =>
    refine fresh_good hO h f ?_ hk
    rw [ExecArith.ofW_ofNat_lt hP.size]
    cases hc : P.creation
    · rw [hP.runtime hc]; rfl
    · obtain ⟨_, known, hcode, hl⟩ := hP.creation hc
      rw [cond_true, T.den_addNum, den_atomOp, hcode, List.length_append, hl, Int.natCast_add]; rfl
  | codecopy => exact codecopy_good hO hE hP h f hk
  | pop =>
    replace hk : X.pop O Γ pc s m e c k = true := hk
    unfold X.pop at hk
    split at hk
    · exact good h f.tail hk
    · exact (hO.fail h hk).elim
  | mload => exact mload_good hO h f hk
  | sload => exact sload_good hO hE hN h f hk
  | sstore => exact sstore_good hO h f hk
  | mstore => exact mstore_good hO h f hk
  | mcopy => exact mcopy_good hO h f hk
  | jumpdest => exact good h f hk
  | push n v => exact lit_good hO h f hk
  | dup n => exact dup_good hO h f hk
  | swap n => exact swap_good hO h f hk
  | log n => exact log_good hO h f hk

theorem exec_sound (hO : O.Sound E) (hE : E.Valid) (hN : N.Sound E) (hP : CodeRel E P code long)
    {Γ : Ctx} {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {i : Instr} {c : C} {k : Next C Bool} {st : State}
    (h : Ctx.holds E Γ) (hr : Rel E code pc s m e st) (hi : decode code pc = i) (hj : isJump i = false)
    (hk : exec O N P Γ pc s m e i c k = true) :
    ∃ st', step code (jumpdests code) E.call st = .inl st' ∧ Goes E code k (pc + width i) st' := by
  subst hi
  rw [hr.eq, step, show (stateOf E code pc s m e).pc = pc from rfl]
  exact exec_good hO hE hN hP h hr.fine hj hk

/-- `RETURN` and `REVERT`. -/
private theorem halt_good (hO : O.Sound E) {Γ : Ctx} {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {c : C}
    {stop : Stop C Bool} {F : List Piece → Ending} (h : Ctx.holds E Γ) (f : Fine E s m e)
    (hk : X.halt O Γ pc s m e c stop F = true) :
    ∃ o l r d, s = o :: l :: r ∧ readMemory (memOf E code m) (o.word E).toNat (l.word E).toNat = piecesOf E code d ∧
      stop Γ e (F d) c = true := by
  unfold X.halt at hk
  split at hk
  · split at hk
    · next d hd =>
      refine ⟨_, _, _, d, rfl, ?_, hk⟩
      rw [num_toNat f.head, num_toNat f.tail.head]
      exact readPieces_sound f.memory hd
    · exact (hO.fail h hk).elim
  · exact (hO.fail h hk).elim

theorem finish_sound (hO : O.Sound E) (hE : E.Valid)
    {Γ : Ctx} {pc : Nat} {s : List T} {m : List Cell} {e : Effects} {i : Instr} {c : C} {stop : Stop C Bool} {st : State}
    (h : Ctx.holds E Γ) (hr : Rel E code pc s m e st) (hi : decode code pc = i)
    (hk : finish O Γ pc s m e i c stop = true) :
    ∃ Γ' r c', Ctx.holds E Γ' ∧ step code (jumpdests code) E.call st = .inr (r.halt E code) ∧ stop Γ' e r c' = true := by
  have _ := hE
  subst hi
  have f := hr.fine
  rw [hr.eq, step, show (stateOf E code pc s m e).pc = pc from rfl]
  generalize decode code pc = i at hk
  cases i with
  | stop => exact ⟨Γ, .ret [], c, h, rfl, hk⟩
  | return_ =>
    obtain ⟨o, l, r, d, rfl, hd, hk⟩ := halt_good (code := code) hO h f hk
    exact ⟨Γ, .ret d, c, h, congrArg (fun b => Sum.inr (Halt.ret b)) hd, hk⟩
  | revert =>
    obtain ⟨o, l, r, d, rfl, hd, hk⟩ := halt_good (code := code) hO h f hk
    exact ⟨Γ, .revert d, c, h, congrArg (fun b => Sum.inr (Halt.revert b)) hd, hk⟩
  | _ => exact (hO.fail h hk).elim

end BarchanVerify.Prove

import BarchanVerify.Spec.Pool
import BarchanVerify.Proof.Ledger

/-!
# Pool accounting (RFC 0018)

Facts about `Spec.Pool`, independent of any bytecode.

* `swap_admitted`: every swap the specification admits returns the exact floor quote, pays
  `0 < out < y`, does not decrease the product, `x·y ≤ (x + d)·(y − out)`, and moves the reserves
  to `(x + d, y − out)`.
* `accounting`: across any finite sequence of admitted actions, failed ones included, the recorded
  reserves equal the pool's balances in the two ledgers, and total shares equal the sum of the
  providers' shares. Admitted means every pool caller is a listed provider other than the pool,
  and no token call moves funds into or out of the pool (`self ∉ moves caller m`): no transfer by
  or to the pool, no `transferFrom` from or to it. Approvals of the pool, balance and allowance
  queries naming it, and the pool's own non-moving calls are admitted.
* `final_burn`: burning every outstanding share returns both reserves and leaves no shares.

`K` is the duplicate-free list of providers, as `Proof.Ledger` lists accounts.
-/

namespace BarchanVerify.Proof.Pool

open Spec.Ledger Spec.Pool Proof.Ledger

/-! ## The quote -/

theorem quote_mul_le (x y d : Nat) : quote x y d * (1000 * x + 997 * d) ≤ 997 * d * y :=
  Nat.div_mul_le_self _ _

theorem quote_lt {x y d : Nat} (hx : 0 < x) (hy : 0 < y) : quote x y d < y := by
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.mul_le_mul_right (1000 * x + 997 * d) hle
  have := quote_mul_le x y d
  have hxy : 0 < x * y := Nat.mul_pos hx hy
  grind

/-- The product of the reserves never falls: `(x + d)·(y − out) ≥ x·y`. -/
theorem quote_product {x y d : Nat} (hx : 0 < x) (hy : 0 < y) :
    x * y ≤ (x + d) * (y - quote x y d) := by
  have hq := quote_lt (d := d) hx hy
  have h := quote_mul_le x y d
  generalize quote x y d = out at hq h
  have h1 : d * out ≤ d * y := Nat.mul_le_mul_left d (Nat.le_of_lt hq)
  have h2 : (x + d) * out ≤ d * y := by grind
  rw [Nat.mul_sub]
  grind

/-! ## Ledger calls and the pool's balance -/

theorem upd_self (f : Nat → Nat) (a v : Nat) : upd f a v a = v := by simp [upd]

theorem upd_other (f : Nat → Nat) {a b : Nat} (v : Nat) (h : b ≠ a) : upd f a v b = f b := by simp [upd, h]

/-- A successful move into `dst` from another account credits `dst`; out of `src` debits it. -/
theorem move_bal {L L' : Ledger} {src dst amount : Nat} (h : move L src dst amount = some L') (a : Nat) :
    (a = dst → a ≠ src → L'.bal a = L.bal a + amount) ∧
    (a = src → a ≠ dst → L'.bal a + amount = L.bal a) ∧
    (a ≠ src → a ≠ dst → L'.bal a = L.bal a) := by
  unfold move at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · next hsd => subst hsd; simp at h; subst h; refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
    · split at h
      · exact absurd h (by simp)
      · next h0 hsd hw =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_, ?_⟩
        · intro ha hs; subst ha; simp [upd_self]
        · intro ha hd; subst ha; simp only [upd_other _ _ hd, upd_self]; omega
        · intro hs hd; simp [upd_other _ _ hd, upd_other _ _ hs]

/-- Unfold a ledger call with zero call value. -/
macro "ledger_step" h:ident : tactic =>
  `(tactic| (unfold Spec.Ledger.step at $h:ident; rw [if_neg (by decide)] at $h:ident; dsimp only at $h:ident))

/-- The accounts whose balances a ledger call can change: the two ends of a transfer. -/
def moves (caller : Nat) : Method → List Nat
  | .transfer dst _ => [caller, dst]
  | .transferFrom src dst _ => [src, dst]
  | _ => []

/-- A ledger call that does not move funds into or out of `a` leaves `a`'s balance. -/
theorem step_bal_frame {L L' : Ledger} {caller : Nat} {m : Method} {r : Nat} {evs : List Spec.Ledger.Event}
    {a : Nat} (h : Spec.Ledger.step L caller 0 m = .ok r evs L') (ha : a ∉ moves caller m) :
    L'.bal a = L.bal a := by
  cases m with
  | totalSupply | balanceOf | allowance =>
    ledger_step h; simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl
  | transfer dst amount =>
    ledger_step h
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    split at h
    · next L₁ hm => simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact (move_bal hm a).2.2 ha.1 ha.2
    · simp at h
  | approve s amount =>
    ledger_step h
    split at h
    · simp at h
    · simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl
  | transferFrom src dst amount =>
    ledger_step h
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    split at h
    · simp at h
    · split at h
      · next L₁ hm => simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact (move_bal hm a).2.2 ha.1 ha.2
      · simp at h

/-- The pool's pull: `transferFrom(src, self, amount)` called by `self` credits `self`. -/
theorem pull_bal {L L' : Ledger} {self src amount r : Nat} {evs : List Spec.Ledger.Event}
    (h : Spec.Ledger.step L self 0 (.transferFrom src self amount) = .ok r evs L') (hs : src ≠ self) :
    L'.bal self = L.bal self + amount := by
  ledger_step h
  split at h
  · simp at h
  · split at h
    · next L₁ hm => simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact (move_bal hm self).1 rfl (Ne.symm hs)
    · simp at h

/-- The pool's payment: `transfer(dst, amount)` called by `self` debits `self`. -/
theorem pay_bal {L L' : Ledger} {self dst amount r : Nat} {evs : List Spec.Ledger.Event}
    (h : Spec.Ledger.step L self 0 (.transfer dst amount) = .ok r evs L') (hd : dst ≠ self) :
    L'.bal self + amount = L.bal self := by
  ledger_step h
  split at h
  · next L₁ hm => simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact (move_bal hm self).2.1 rfl (Ne.symm hd)
  · simp at h

/-! ## Settlement -/

/-- What a token call does to the pool's balance in ledger `x`. -/
def delta (x : Bool) : TokenCall → Int
  | .pull t _ a => if t = x then a else 0
  | .pay t _ a => if t = x then -a else 0

theorem ledger_set (w : World) (t x : Bool) (L : Ledger) :
    (w.setLedger t L).ledger x = if t = x then L else w.ledger x := by
  cases t <;> cases x <;> rfl

theorem setLedger_pool (w : World) (t : Bool) (L : Ledger) : (w.setLedger t L).pool = w.pool := by
  cases t <;> rfl

theorem settle_pool {self : Nat} {faults : Nat → Bool} :
    ∀ {tcs : List TokenCall} {w w' : World} {i : Nat} {evs : List Spec.Pool.Event},
      settle self faults w i tcs = some (w', evs) → w'.pool = w.pool
  | [], w, w', i, evs, h => by simp [settle] at h; rw [← h.1]
  | tc :: rest, w, w', i, evs, h => by
    unfold settle at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · next w₁ evs₁ hr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, settle_pool hr, setLedger_pool]

/-- After settlement, the pool's balance in each ledger moved by exactly the calls' amounts. -/
theorem settle_bal {self : Nat} {faults : Nat → Bool} :
    ∀ {tcs : List TokenCall} {w w' : World} {i : Nat} {evs : List Spec.Pool.Event},
      settle self faults w i tcs = some (w', evs) → (∀ tc ∈ tcs, tc.party ≠ self) →
      ∀ x, ((w'.ledger x).bal self : Int) = (w.ledger x).bal self + (tcs.map (delta x)).sum
  | [], w, w', i, evs, h, _, x => by simp [settle] at h; rw [← h.1]; simp
  | tc :: rest, w, w', i, evs, h, hp, x => by
    unfold settle at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · next r evs₀ L hL =>
        split at h
        · simp at h
        · next w₁ evs₁ hr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, settle_bal hr (fun t ht => hp t (List.mem_cons_of_mem _ ht)) x, ledger_set]
          have hparty := hp tc List.mem_cons_self
          simp only [List.map_cons, List.sum_cons]
          cases tc with
          | pull t src a =>
            simp only [TokenCall.token, TokenCall.method, TokenCall.party] at hL hparty ⊢
            have := pull_bal hL hparty
            by_cases htx : t = x
            · subst htx; simp only [delta, if_true, this]; push_cast; omega
            · simp [delta, htx]
          | pay t dst a =>
            simp only [TokenCall.token, TokenCall.method, TokenCall.party] at hL hparty ⊢
            have := pay_bal hL hparty
            by_cases htx : t = x
            · subst htx; simp only [delta, if_true]; omega
            · simp [delta, htx]

/-! ## What each admitted operation did -/

section Ops

variable {self caller : Nat} {faults : Nat → Bool} {w : World} {o : Outcome}

theorem swap_some {xForY : Bool} {d minOut : Nat} (h : step self caller faults w (.swap xForY d minOut) = some o) :
    let x := w.pool.input xForY
    let y := w.pool.output xForY
    ∃ w' evs, d ≤ CAP ∧ minOut ≤ CAP ∧ 0 < x ∧ 0 < y ∧ 0 < d ∧ 0 < quote x y d ∧ minOut ≤ quote x y d ∧
      x + d ≤ CAP ∧
      settle self faults w 0 [.pull xForY caller d, .pay (!xForY) caller (quote x y d)] = some (w', evs) ∧
      o = ⟨{ w' with pool := w.pool.setReserves xForY (x + d) (y - quote x y d) }, [quote x y d],
        evs ++ [.swap caller d (quote x y d) xForY]⟩ := by
  unfold Spec.Pool.step at h
  dsimp only at h
  split at h
  next => simp at h
  next h1 =>
  split at h
  next => simp at h
  next h2 =>
  split at h
  next => simp at h
  next h3 =>
  split at h
  next => simp at h
  next w' evs hs =>
  simp only [Option.some.injEq] at h
  simp only [not_or, Nat.not_lt] at h1 h2 h3
  exact ⟨w', evs, h1.1, h1.2, Nat.pos_of_ne_zero h2.1, Nat.pos_of_ne_zero h2.2.1, Nat.pos_of_ne_zero h2.2.2,
    Nat.pos_of_ne_zero h3.1, h3.2.1, h3.2.2, hs, h.symm⟩

theorem seed_some {ax ay : Nat} (h : step self caller faults w (.seed ax ay) = some o) :
    ∃ w' evs, ax ≤ CAP ∧ ay ≤ CAP ∧ w.pool.total = 0 ∧ 0 < ax ∧ 0 < ay ∧
      settle self faults w 0 [.pull true caller ax, .pull false caller ay] = some (w', evs) ∧
      o = ⟨{ w' with pool := ⟨ax, ay, ax, credit w.pool.shares caller ax⟩ }, [ax],
        evs ++ [.deposit caller ax ax ay]⟩ := by
  unfold Spec.Pool.step at h
  dsimp only at h
  split at h
  next => simp at h
  next h1 =>
  split at h
  next => simp at h
  next h2 =>
  split at h
  next => simp at h
  next w' evs hs =>
  simp only [Option.some.injEq] at h
  simp only [not_or, Nat.not_lt, Decidable.not_not] at h1 h2
  exact ⟨w', evs, h1.1, h1.2, h2.1, Nat.pos_of_ne_zero h2.2.1, Nat.pos_of_ne_zero h2.2.2, hs, h.symm⟩

theorem add_some {s maxX maxY : Nat} (h : step self caller faults w (.add s maxX maxY) = some o) :
    let p := w.pool
    let cx := ceilDiv (s * p.rx) p.total
    let cy := ceilDiv (s * p.ry) p.total
    ∃ w' evs, s ≤ CAP ∧ 0 < p.total ∧ 0 < s ∧ cx ≤ maxX ∧ cy ≤ maxY ∧ p.total + s ≤ CAP ∧
      p.rx + cx ≤ CAP ∧ p.ry + cy ≤ CAP ∧
      settle self faults w 0 [.pull true caller cx, .pull false caller cy] = some (w', evs) ∧
      o = ⟨{ w' with pool := ⟨p.rx + cx, p.ry + cy, p.total + s, credit p.shares caller s⟩ }, [cx, cy],
        evs ++ [.deposit caller s cx cy]⟩ := by
  unfold Spec.Pool.step at h
  dsimp only at h
  split at h
  next => simp at h
  next h1 =>
  split at h
  next => simp at h
  next h2 =>
  split at h
  next => simp at h
  next h3 =>
  split at h
  next => simp at h
  next w' evs hs =>
  simp only [Option.some.injEq] at h
  simp only [not_or, Nat.not_lt] at h1 h2 h3
  exact ⟨w', evs, h1.1, Nat.pos_of_ne_zero h2.1, Nat.pos_of_ne_zero h2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
    h3.2.2.2.2, hs, h.symm⟩

theorem remove_some {s minX minY : Nat} (h : step self caller faults w (.remove s minX minY) = some o) :
    let p := w.pool
    let px := s * p.rx / p.total
    let py := s * p.ry / p.total
    ∃ w' evs, s ≤ CAP ∧ 0 < s ∧ s ≤ p.shares caller ∧ 0 < px ∧ 0 < py ∧ minX ≤ px ∧ minY ≤ py ∧
      settle self faults w 0 [.pay true caller px, .pay false caller py] = some (w', evs) ∧
      o = ⟨{ w' with pool := ⟨p.rx - px, p.ry - py, p.total - s, upd p.shares caller (p.shares caller - s)⟩ },
        [px, py], evs ++ [.withdraw caller s px py]⟩ := by
  unfold Spec.Pool.step at h
  dsimp only at h
  split at h
  next => simp at h
  next h1 =>
  split at h
  next => simp at h
  next h2 =>
  split at h
  next => simp at h
  next h3 =>
  split at h
  next => simp at h
  next w' evs hs =>
  simp only [Option.some.injEq] at h
  simp only [not_or, Nat.not_lt] at h1 h2 h3
  exact ⟨w', evs, h1.1, Nat.pos_of_ne_zero h2.1, h2.2, Nat.pos_of_ne_zero h3.1, Nat.pos_of_ne_zero h3.2.1,
    h3.2.2.1, h3.2.2.2, hs, h.symm⟩

end Ops

/-! ## Swaps -/

/-- **Every admitted swap.** It returns the exact floor quote `out`, with `0 < out < y` and
`out ≥ minOut`; the reserve product does not fall; the reserves become `(x + d, y − out)`; shares
are untouched. -/
theorem swap_admitted {self caller : Nat} {faults : Nat → Bool} {w : World} {o : Outcome} {xForY : Bool}
    {d minOut : Nat} (h : step self caller faults w (.swap xForY d minOut) = some o) :
    let x := w.pool.input xForY
    let y := w.pool.output xForY
    let out := quote x y d
    o.ret = [out] ∧ out = 997 * d * y / (1000 * x + 997 * d) ∧ 0 < out ∧ out < y ∧ minOut ≤ out ∧
      x * y ≤ (x + d) * (y - out) ∧
      o.world.pool.input xForY = x + d ∧ o.world.pool.output xForY = y - out ∧
      o.world.pool.total = w.pool.total ∧ o.world.pool.shares = w.pool.shares := by
  obtain ⟨w', evs, -, -, hx, hy, -, hpos, hmin, -, -, rfl⟩ := swap_some h
  refine ⟨rfl, rfl, hpos, quote_lt hx hy, hmin, quote_product hx hy, ?_, ?_, ?_, ?_⟩ <;>
    cases xForY <;> rfl

/-! ## The accounting invariant -/

theorem le_sumK {K : List Nat} {a : Nat} (f : Nat → Nat) (ha : a ∈ K) : f a ≤ sumK K f := by
  induction K with
  | nil => simp at ha
  | cons b K ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · have := ih ha; simp; omega

/-- The pool at `self` and its providers `K`: reserves are the pool's ledger balances, total shares
the providers' sum, no shares outside `K`, no reserves without shares, and every reserve and the
total within `CAP`. -/
structure Inv (addr : Nat) (K : List Nat) (w : World) : Prop where
  nodup : K.Nodup
  sum : w.pool.total = sumK K w.pool.shares
  outside : ∀ a, a ∉ K → w.pool.shares a = 0
  rx : w.pool.rx = w.lx.bal addr
  ry : w.pool.ry = w.ly.bal addr
  empty : w.pool.total = 0 → w.pool.rx = 0 ∧ w.pool.ry = 0
  caps : w.pool.rx ≤ CAP ∧ w.pool.ry ≤ CAP ∧ w.pool.total ≤ CAP

/-- An action the theorems cover. A pool operation comes from a listed provider other than the
pool. A token call moves no funds into or out of the pool (`self ∉ moves caller m`): no
unsolicited balance changes. Every other token call is admitted, including an approval of the
pool and any call by the pool that moves none of its funds. -/
def Admitted (self : Nat) (K : List Nat) : Action → Prop
  | .pool caller _ _ => caller ≠ self ∧ caller ∈ K
  | .token _ caller m => self ∉ moves caller m

/-- A provider's `approve(pool, v)` on either token, as RFC 0018's examples make before a swap, is
admitted. -/
theorem approve_pool_admitted (self : Nat) (K : List Nat) (x : Bool) (caller v : Nat) :
    Admitted self K (.token x caller (.approve self v)) := by
  simp [Admitted, moves]

theorem sumK_zero : ∀ K : List Nat, sumK K (fun _ => 0) = 0
  | [] => rfl
  | _ :: K => by rw [sumK_cons, sumK_zero K]

theorem fresh_inv {self : Nat} {K : List Nat} {lx ly : Ledger} (hK : K.Nodup) (hx : lx.bal self = 0)
    (hy : ly.bal self = 0) : Inv self K ⟨fresh, lx, ly⟩ where
  nodup := hK
  sum := (sumK_zero K).symm
  outside := fun _ _ => rfl
  rx := hx.symm
  ry := hy.symm
  empty := fun _ => ⟨rfl, rfl⟩
  caps := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem ledger_true (w : World) : w.ledger true = w.lx := rfl
theorem ledger_false (w : World) : w.ledger false = w.ly := rfl

/-- The pool's balances after a two-call settlement. -/
theorem settle_two {self : Nat} {faults : Nat → Bool} {w w' : World} {evs : List Spec.Pool.Event}
    {t1 t2 : TokenCall} (h : settle self faults w 0 [t1, t2] = some (w', evs)) (h1 : t1.party ≠ self)
    (h2 : t2.party ≠ self) :
    (w'.lx.bal self : Int) = w.lx.bal self + delta true t1 + delta true t2 ∧
    (w'.ly.bal self : Int) = w.ly.bal self + delta false t1 + delta false t2 ∧ w'.pool = w.pool := by
  have hp : ∀ tc ∈ [t1, t2], tc.party ≠ self := by simp [h1, h2]
  have hx := settle_bal h hp true
  have hy := settle_bal h hp false
  simp only [ledger_true, ledger_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx hy
  exact ⟨by omega, by omega, settle_pool h⟩

theorem credit_sum {K : List Nat} {f : Nat → Nat} {a : Nat} (v : Nat) (ha : a ∈ K) (hK : K.Nodup) :
    sumK K (credit f a v) = sumK K f + v := by
  have := sumK_upd f (f a + v) ha hK
  unfold credit; omega

theorem credit_outside {K : List Nat} {f : Nat → Nat} {a : Nat} (v : Nat) (ha : a ∈ K)
    (h : ∀ b, b ∉ K → f b = 0) : ∀ b, b ∉ K → credit f a v b = 0 := by
  intro b hb
  have : b ≠ a := fun e => hb (e ▸ ha)
  simp [credit, upd, this, h b hb]

theorem step_inv {self caller : Nat} {K : List Nat} {faults : Nat → Bool} {w : World} {op : Op}
    {o : Outcome} (hI : Inv self K w) (hc : caller ≠ self) (hK : caller ∈ K)
    (h : step self caller faults w op = some o) : Inv self K o.world := by
  obtain ⟨hnd, hsum, hout, hrx, hry, hempty, hcap⟩ := hI
  cases op with
  | swap xForY d minOut =>
    obtain ⟨w', evs, -, -, hx, hy, -, -, -, hcapd, hs, rfl⟩ := swap_some h
    have hq := quote_lt (d := d) hx hy
    have hb := settle_two hs hc hc
    obtain ⟨hcx, hcy, hct⟩ := hcap
    have hne : w.pool.total ≠ 0 := by
      intro e; have := hempty e; cases xForY <;> simp_all [Pool.input]
    generalize quote (w.pool.input xForY) (w.pool.output xForY) d = out at hb hq
    cases xForY
    · simp only [delta, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] at hb
      simp only [Pool.input, Pool.output] at hx hy hq hcapd
      obtain ⟨hbx, hby, hbp⟩ := hb
      refine ⟨hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pool.setReserves, Pool.input, Pool.output] <;>
        first | omega | exact hsum | exact hout | exact fun e => absurd e hne
    · simp only [delta, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] at hb
      simp only [Pool.input, Pool.output] at hx hy hq hcapd
      obtain ⟨hbx, hby, hbp⟩ := hb
      refine ⟨hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pool.setReserves, Pool.input, Pool.output] <;>
        first | omega | exact hsum | exact hout | exact fun e => absurd e hne
  | seed ax ay =>
    obtain ⟨w', evs, hax, hay, ht, hax0, hay0, hs, rfl⟩ := seed_some h
    have hb := settle_two hs hc hc
    simp only [delta, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at hb
    have := hempty ht
    have hz : sumK K w.pool.shares = 0 := by omega
    exact ⟨hnd, by simp only; rw [credit_sum ax hK hnd]; omega, credit_outside ax hK hout,
      by simp only; omega, by simp only; omega, fun e => by simp only at e; omega,
      by simp only; omega⟩
  | add s maxX maxY =>
    obtain ⟨w', evs, -, -, hs0, -, -, hcs, hcx, hcy, hs, rfl⟩ := add_some h
    have hb := settle_two hs hc hc
    simp only [delta, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at hb
    exact ⟨hnd, by simp only; rw [credit_sum s hK hnd]; omega, credit_outside s hK hout,
      by simp only; omega, by simp only; omega, fun e => by simp only at e; omega,
      by simp only; omega⟩
  | remove s minX minY =>
    obtain ⟨w', evs, -, hs0, hsc, -, -, -, -, hs, rfl⟩ := remove_some h
    have hb := settle_two hs hc hc
    simp only [delta, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false] at hb
    have hle := le_sumK w.pool.shares hK
    have hupd := sumK_upd w.pool.shares (w.pool.shares caller - s) hK hnd
    obtain ⟨hcx, hcy, hct⟩ := hcap
    refine ⟨hnd, by simp only; omega, ?_, by simp only; omega, by simp only; omega, ?_,
      ⟨Nat.le_trans (Nat.sub_le _ _) hcx, Nat.le_trans (Nat.sub_le _ _) hcy, Nat.le_trans (Nat.sub_le _ _) hct⟩⟩
    · intro b hb'
      have : b ≠ caller := fun e => hb' (e ▸ hK)
      simp [upd, this, hout b hb']
    · intro e
      simp only at e
      have hst : s = w.pool.total := by omega
      have htp : 0 < w.pool.total := by omega
      simp only [hst, Nat.mul_div_cancel_left _ htp]
      omega

theorem next_inv {self : Nat} {K : List Nat} {w : World} {a : Action} (hI : Inv self K w)
    (ha : Admitted self K a) : Inv self K (a.next self w) := by
  cases a with
  | pool caller op faults =>
    simp only [Action.next]
    split
    · next o ho => exact step_inv hI ha.1 ha.2 ho
    · exact hI
  | token x caller m =>
    simp only [Action.next]
    split
    · next r evs L hL =>
      have hbal := step_bal_frame hL ha
      obtain ⟨hnd, hsum, hout, hrx, hry, hempty, hcap⟩ := hI
      cases x <;> simp only [World.ledger] at hbal <;>
        exact ⟨hnd, hsum, hout, by simp [World.setLedger]; omega, by simp [World.setLedger]; omega, hempty, hcap⟩
    · exact hI

/-- **Accounting.** From a state satisfying the invariant (`fresh_inv` gives one), after any finite
sequence of admitted actions, successful or failed, the recorded reserves equal the pool's balances
in the two ledgers and the total equals the sum of the providers' shares. -/
theorem accounting {self : Nat} {K : List Nat} {w : World} {acts : List Action} (hI : Inv self K w)
    (ha : ∀ a ∈ acts, Admitted self K a) :
    Inv self K (run self w acts) := by
  induction acts generalizing w with
  | nil => exact hI
  | cons a rest ih =>
    exact ih (next_inv hI (ha a List.mem_cons_self)) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

/-- The equalities `accounting` states, from a fresh pool. -/
theorem accounting_fresh {self : Nat} {K : List Nat} {lx ly : Ledger} {acts : List Action} (hK : K.Nodup)
    (hx : lx.bal self = 0) (hy : ly.bal self = 0) (ha : ∀ a ∈ acts, Admitted self K a) :
    let w := run self ⟨fresh, lx, ly⟩ acts
    w.pool.rx = w.lx.bal self ∧ w.pool.ry = w.ly.bal self ∧ w.pool.total = sumK K w.pool.shares := by
  have h := accounting (fresh_inv hK hx hy) ha
  exact ⟨Inv.rx h, Inv.ry h, Inv.sum h⟩

/-! ## The final burn -/

/-- **Final burn.** A successful burn of every outstanding share (only a provider who owns them all
can make one) pays out both reserves exactly, leaves the pool nothing in either ledger, and leaves
no account a share. -/
theorem final_burn {self caller : Nat} {K : List Nat} {faults : Nat → Bool} {w : World} {o : Outcome}
    {minX minY : Nat} (hI : Inv self K w) (hc : caller ≠ self) (hK : caller ∈ K)
    (h : step self caller faults w (.remove w.pool.total minX minY) = some o) :
    o.ret = [w.pool.rx, w.pool.ry] ∧ o.world.pool.rx = 0 ∧ o.world.pool.ry = 0 ∧
      o.world.lx.bal self = 0 ∧ o.world.ly.bal self = 0 ∧ o.world.pool.total = 0 ∧
      ∀ a, o.world.pool.shares a = 0 := by
  have hI' := step_inv hI hc hK h
  obtain ⟨w', evs, -, hs0, -, -, -, -, -, -, rfl⟩ := remove_some h
  have hdiv : w.pool.total * w.pool.rx / w.pool.total = w.pool.rx := Nat.mul_div_cancel_left _ hs0
  have hdiv' : w.pool.total * w.pool.ry / w.pool.total = w.pool.ry := Nat.mul_div_cancel_left _ hs0
  obtain ⟨-, hsum, hout, hrx, hry, -, -⟩ := hI'
  simp only [hdiv, hdiv', Nat.sub_self] at hsum hout hrx hry ⊢
  refine ⟨trivial, trivial, trivial, hrx.symm, hry.symm, trivial, ?_⟩
  intro a
  by_cases ha : a ∈ K
  · have := le_sumK (upd w.pool.shares caller (w.pool.shares caller - w.pool.total)) ha
    omega
  · exact hout a ha

/-! ## RFC 0018's examples, evaluated in the specification -/

theorem example_quotes :
    quote 1000 10000 100 = 906 ∧ 1100 * (10000 - 906) = 10003400 ∧
    quote 10000 1000 100 = 9 ∧ quote 10000 1000 1 = 0 ∧
    quote (2 ^ 80) 1997 (2 ^ 80) = 997 ∧ quote (2 ^ 80) 1997 (2 ^ 80 - 1) = 996 ∧
    -- The fee-less mutant pays 909.
    100 * 10000 / (1000 + 100) = 909 := by decide

/-- After the 906 swap, adding 10 shares costs (11, 91) and burning them pays (11, 90); the first
provider's 1000 shares then pay (1100, 9095). -/
theorem example_liquidity :
    ceilDiv (10 * 1100) 1000 = 11 ∧ ceilDiv (10 * 9094) 1000 = 91 ∧
    10 * 1111 / 1010 = 11 ∧ 10 * 9185 / 1010 = 90 ∧
    1000 * 1100 / 1000 = 1100 ∧ 1000 * 9095 / 1000 = 9095 := by decide

end BarchanVerify.Proof.Pool

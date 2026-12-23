import BarchanVerify.Spec.Vault
import BarchanVerify.Proof.Pool
import BarchanVerify.Proof.TokenStorage

/-!
# Vault accounting (RFC 0033)

Facts about `Spec.Vault`, independent of any bytecode.

* `deposit_rounds`, `redeem_rounds`: each conversion a step uses is the exact floor, so neither
  favours the caller. `round_trip`: redeeming what a deposit just minted never returns more than was
  paid. `step_rate`: no operation lowers the assets behind each share.
* `asset_moved`: an operation moves exactly the assets it reports, and mints or burns exactly the
  shares it reports.
* `accounting`: over any finite sequence of admitted actions, failed ones included, the share supply
  is the sum of the holders' shares, and it is at most `totalAssets`, which is at most the vault's
  asset balance. `accounting_exact`: the last is an equality while nobody sends assets straight to
  the vault. Admitted means every account is listed in `K` and no caller is the vault itself.
* `redeem_succeeds`: a holder can always redeem what they own.
* `last_redemption`: redeeming every outstanding share pays every counted asset.
-/

namespace BarchanVerify.Proof.Vault

open Spec.Ledger Spec.Vault Proof.Ledger
open Proof.Pool (upd_self upd_other move_bal pull_bal pay_bal moves step_bal_frame sumK_zero le_sumK)

/-! ## Rounding -/

theorem down_le {x n d : Nat} (h : n ≤ d) : down x n d ≤ x := by
  unfold down
  split
  · exact Nat.le_refl x
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm d x]; exact Nat.mul_le_mul_left x h)

/-- The conversion is the exact floor: `y·d ≤ x·n < (y + 1)·d`. -/
theorem down_floor {x n d : Nat} (hd : d ≠ 0) :
    down x n d * d ≤ x * n ∧ x * n < (down x n d + 1) * d := by
  unfold down
  rw [if_neg hd]
  exact ⟨Nat.div_mul_le_self _ _, by
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.div_add_mod (x * n) d
    have := Nat.mod_lt (x * n) (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_comm] at h
    omega⟩

/-- Rounding up is the exact ceiling, and never below rounding down. -/
theorem down_le_up (x n d : Nat) : down x n d ≤ up x n d := by
  unfold down up
  split
  · exact Nat.le_refl x
  · exact Nat.div_le_div_right (by omega)

/-- EIP-4626's bound: minting the shares a deposit buys never costs more than the deposit. -/
theorem previewMint_previewDeposit (w : World) (a : Nat) (ht : w.total ≠ 0) :
    previewMint w (previewDeposit w a) ≤ a := by
  unfold previewMint previewDeposit
  by_cases hd : w.managed = 0
  · simp only [up, down, hd, if_true, if_neg ht, Nat.mul_zero, Nat.zero_add]
    rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
  · have h := (down_floor (x := a) (n := w.total) hd).1
    generalize down a w.total w.managed = y at h
    unfold up
    rw [if_neg ht]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ht), Nat.succ_mul]
    omega

/-! ## Steps -/

/-- What a successful step did. -/
theorem step_some {self caller : Nat} {w : World} {op : Op} {o : Outcome}
    (h : Spec.Vault.step self caller w op = some o) :
    op.Admitted caller w ∧ ∃ r evs L, Spec.Ledger.step w.ledger self 0 (op.method self caller w) = .ok r evs L ∧
      o = ⟨(op.settle caller w L).1, (op.settle caller w L).2.1, evs.map .asset ++ [(op.settle caller w L).2.2]⟩ := by
  unfold Spec.Vault.step at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
    split at h
    · cases h
    · next r evs L hs =>
      simp only [Option.some.injEq] at h
      exact ⟨r, evs, L, hs, h.symm⟩
  · cases h

theorem step_isSome {self caller : Nat} {w : World} {op : Op} :
    (Spec.Vault.step self caller w op).isSome ↔
      op.Admitted caller w ∧ Spec.Ledger.step w.ledger self 0 (op.method self caller w) ≠ .revert := by
  unfold Spec.Vault.step
  split
  · next ha => split <;> simp_all
  · next ha => simp [ha]

/-- The accounting invariant of the vault at `addr` over the accounts `K`. -/
structure Inv (addr : Nat) (K : List Nat) (w : World) : Prop where
  ledger : Proof.Ledger.Inv K w.ledger
  sum : sumK K w.shares = w.total
  outside : ∀ a, a ∉ K → w.shares a = 0
  /-- The vault holds what it counts. -/
  backed : w.managed ≤ w.ledger.bal addr
  /-- A share is worth at least one asset. -/
  rate : w.total ≤ w.managed
  /-- With no share outstanding, nothing is counted. -/
  empty : w.total = 0 → w.managed = 0
  cap : w.managed ≤ CAP
  /-- The vault has approved nobody. -/
  allow : ∀ s, w.ledger.allow addr s = 0

theorem Inv.owned_le {self : Nat} {K : List Nat} {w : World} (h : Inv self K w) (a : Nat) :
    w.shares a ≤ w.total := by
  by_cases ha : a ∈ K
  · rw [← h.sum]; exact le_sumK w.shares ha
  · rw [h.outside a ha]; exact Nat.zero_le _

/-- The payout of owned shares is within what is counted. -/
theorem redeem_le {T M s : Nat} (hs : s ≤ T) (h0 : T = 0 → M = 0) : down s M T ≤ M := by
  unfold down
  split
  · next h => rw [h0 h]; omega
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right M hs)

/-- Rounding a payout down keeps every remaining share worth at least one asset. -/
theorem redeem_rate {T M s : Nat} (hs : s ≤ T) (hr : T ≤ M) (h0 : T = 0 → M = 0) :
    T - s ≤ M - down s M T := by
  by_cases hT : T = 0
  · omega
  · have hf := (down_floor (x := s) (n := M) hT).1
    have hle := redeem_le hs h0
    generalize down s M T = q at hf hle
    apply Nat.le_of_mul_le_mul_right (c := T) ?_ (Nat.pos_of_ne_zero hT)
    have h1 : (T - s) * T ≤ (T - s) * M := Nat.mul_le_mul_left _ hr
    have h2 : (M - q) * T = M * T - q * T := Nat.sub_mul ..
    have h3 : (T - s) * M = T * M - s * M := Nat.sub_mul ..
    have h4 : T * M = M * T := Nat.mul_comm ..
    omega

/-- `deposit` mints the exact floor of `assets·S/A`, or one share per asset in an empty vault. -/
theorem deposit_rounds {self caller assets receiver : Nat} {w : World} {o : Outcome}
    (h : Spec.Vault.step self caller w (.deposit assets receiver) = some o) :
    ∃ s, o.ret = [s] ∧ 0 < s ∧ (w.managed = 0 → s = assets) ∧
      (w.managed ≠ 0 → s * w.managed ≤ assets * w.total ∧ assets * w.total < (s + 1) * w.managed) := by
  obtain ⟨ha, r, evs, L, -, rfl⟩ := step_some h
  exact ⟨_, rfl, ha.2.2.1, fun h0 => by simp [previewDeposit, down, h0], fun h0 => down_floor h0⟩

/-- `redeem` pays the exact floor of `shares·A/S`. -/
theorem redeem_rounds {self caller shares receiver owner : Nat} {w : World} {o : Outcome}
    (h : Spec.Vault.step self caller w (.redeem shares receiver owner) = some o) (ht : w.total ≠ 0) :
    ∃ a, o.ret = [a] ∧ a * w.total ≤ shares * w.managed ∧ shares * w.managed < (a + 1) * w.total := by
  obtain ⟨-, r, evs, L, -, rfl⟩ := step_some h
  exact ⟨_, rfl, down_floor ht⟩

/-- **No operation dilutes a share.** The rate `totalAssets / totalSupply` never falls:
`A·S' ≤ A'·S`. -/
theorem step_rate {self caller : Nat} {w : World} {op : Op} {o : Outcome}
    (h : Spec.Vault.step self caller w op = some o) :
    w.managed * o.world.total ≤ o.world.managed * w.total := by
  obtain ⟨ha, r, evs, L, -, rfl⟩ := step_some h
  cases op with
  | deposit assets receiver =>
    simp only [Op.settle, previewDeposit]
    by_cases h0 : w.managed = 0
    · simp [h0]
    · have := (down_floor (x := assets) (n := w.total) h0).1
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w.managed (down ..)]
      omega
  | redeem shares receiver owner =>
    simp only [Op.settle, previewRedeem]
    by_cases h0 : w.total = 0
    · simp [h0]
    · have := (down_floor (x := shares) (n := w.managed) h0).1
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm w.managed shares]
      omega
  | donate assets =>
    simp only [Op.settle]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Redeeming the shares a deposit just minted never pays more than the deposit. -/
theorem round_trip {self caller assets receiver : Nat} {w : World} {o : Outcome}
    (h : Spec.Vault.step self caller w (.deposit assets receiver) = some o) :
    previewRedeem o.world (previewDeposit w assets) ≤ assets := by
  obtain ⟨ha, r, evs, L, -, rfl⟩ := step_some h
  have hs := ha.2.2.1
  simp only [Op.settle, previewRedeem]
  have key : previewDeposit w assets * w.managed ≤ assets * w.total := by
    by_cases h0 : w.managed = 0
    · simp [h0]
    · exact (down_floor h0).1
  generalize previewDeposit w assets = s at hs key
  unfold down
  rw [if_neg (by omega)]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w.total assets, Nat.mul_comm s assets]
  omega

/-! ## The asset's ledger -/

/-- An asset call by someone other than the vault cannot spend the vault's assets, and leaves its
approvals empty. -/
theorem foreign_call {L L' : Ledger} {self caller : Nat} {m : Method} {r : Nat} {evs : List Spec.Ledger.Event}
    (h : Spec.Ledger.step L caller 0 m = .ok r evs L') (hc : caller ≠ self) (ha : ∀ s, L.allow self s = 0) :
    L.bal self ≤ L'.bal self ∧ ∀ s, L'.allow self s = 0 := by
  cases m with
  | totalSupply | balanceOf | allowance =>
    ledger_step h; simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact ⟨Nat.le_refl _, ha⟩
  | transfer dst amount =>
    ledger_step h
    split at h
    · next L₁ hm =>
      simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      have hb := move_bal hm self
      refine ⟨?_, fun s => by rw [(Proof.TokenStorage.move_allow hm).1]; exact ha s⟩
      by_cases hd : self = dst
      · rw [hb.1 hd (Ne.symm hc)]; omega
      · rw [hb.2.2 (Ne.symm hc) hd]; exact Nat.le_refl _
    · cases h
  | approve s amount =>
    ledger_step h
    split at h
    · cases h
    · simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact ⟨Nat.le_refl _, fun s => by simp [Ne.symm hc, ha s]⟩
  | transferFrom src dst amount =>
    ledger_step h
    split at h
    · cases h
    · next hal =>
      split at h
      · next L₁ hm =>
        simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        have hb := move_bal hm self
        have hal' := (Proof.TokenStorage.move_allow hm).1
        by_cases hs : self = src
        · subst hs
          rw [ha caller] at hal
          have h0 : amount = 0 := by omega
          subst h0
          refine ⟨?_, fun s => ?_⟩
          · by_cases hd : self = dst
            · subst hd
              unfold move at hm; split at hm
              · cases hm
              · simp at hm; subst hm; exact Nat.le_refl _
            · have := hb.2.1 rfl hd
              show L.bal self ≤ L₁.bal self; omega
          · simp only [if_true, upd, ha caller, hal']
            split <;> first | rfl | exact ha s
        · refine ⟨?_, fun s => by simp only [if_neg hs, hal']; exact ha s⟩
          show L.bal self ≤ L₁.bal self
          by_cases hd : self = dst
          · rw [hb.1 hd hs]; omega
          · rw [hb.2.2 hs hd]; exact Nat.le_refl _
      · cases h

/-- The vault's own calls leave its approvals empty. -/
theorem own_call_allow {L L' : Ledger} {self caller : Nat} {w : World} {op : Op} {r : Nat}
    {evs : List Spec.Ledger.Event} (h : Spec.Ledger.step L self 0 (op.method self caller w) = .ok r evs L')
    (hc : caller ≠ self) (ha : ∀ s, L.allow self s = 0) : ∀ s, L'.allow self s = 0 := by
  cases op with
  | redeem shares receiver owner =>
    unfold Op.method at h
    ledger_step h
    split at h
    · next L₁ hm =>
      simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact fun s => by rw [(Proof.TokenStorage.move_allow hm).1]; exact ha s
    · cases h
  | deposit assets | donate assets =>
    unfold Op.method at h
    ledger_step h
    split at h
    · cases h
    · split at h
      · next L₁ hm =>
        simp only [Result.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact fun s => by simp only [if_neg (Ne.symm hc), (Proof.TokenStorage.move_allow hm).1]; exact ha s
      · cases h

/-- **Exact asset and share movement.** A deposit moves its assets from the caller to the vault and
adds its shares to the receiver and the supply. A redemption moves the reported assets from the
vault to the receiver and takes the shares from the owner and the supply. A donation moves its
assets from the caller and changes no share. -/
theorem asset_moved {self caller : Nat} {w : World} {op : Op} {o : Outcome}
    (h : Spec.Vault.step self caller w op = some o) (hc : caller ≠ self) :
    match op with
    | .deposit assets receiver => ∃ s, o.ret = [s] ∧
        o.world.ledger.bal self = w.ledger.bal self + assets ∧
        o.world.ledger.bal caller + assets = w.ledger.bal caller ∧
        o.world.managed = w.managed + assets ∧ o.world.total = w.total + s ∧
        o.world.shares receiver = w.shares receiver + s ∧ ∀ a, a ≠ receiver → o.world.shares a = w.shares a
    | .redeem shares receiver owner => ∃ a, o.ret = [a] ∧
        (receiver ≠ self → o.world.ledger.bal self + a = w.ledger.bal self ∧
          o.world.ledger.bal receiver = w.ledger.bal receiver + a) ∧
        o.world.managed = w.managed - a ∧ o.world.total = w.total - shares ∧
        o.world.shares owner + shares = w.shares owner ∧ ∀ b, b ≠ owner → o.world.shares b = w.shares b
    | .donate assets => o.ret = [] ∧
        o.world.ledger.bal self = w.ledger.bal self + assets ∧
        o.world.ledger.bal caller + assets = w.ledger.bal caller ∧
        o.world.managed = w.managed + assets ∧ o.world.total = w.total ∧ o.world.shares = w.shares := by
  obtain ⟨ha, r, evs, L, hs, rfl⟩ := step_some h
  have pulled : ∀ {assets}, Spec.Ledger.step w.ledger self 0 (.transferFrom caller self assets) = .ok r evs L →
      L.bal self = w.ledger.bal self + assets ∧ L.bal caller + assets = w.ledger.bal caller := by
    intro assets hs
    refine ⟨pull_bal hs hc, ?_⟩
    ledger_step hs
    split at hs
    · cases hs
    · split at hs
      · next L₁ hm => simp only [Result.ok.injEq] at hs; obtain ⟨-, -, rfl⟩ := hs; exact (move_bal hm caller).2.1 rfl hc
      · cases hs
  cases op with
  | deposit assets receiver =>
    exact ⟨_, rfl, (pulled hs).1, (pulled hs).2, rfl, rfl, by simp [Op.settle, upd_self],
      fun a hne => by simp [Op.settle, upd_other _ _ hne]⟩
  | donate assets => exact ⟨rfl, (pulled hs).1, (pulled hs).2, rfl, rfl, rfl⟩
  | redeem shares receiver owner =>
    have hle : shares ≤ w.shares owner := ha.2
    refine ⟨_, rfl, fun hr => ?_, rfl, rfl, by simp only [Op.settle, upd_self]; omega,
      fun a hne => by simp [Op.settle, upd_other _ _ hne]⟩
    unfold Op.method at hs
    ledger_step hs
    split at hs
    · next L₁ hm =>
      simp only [Result.ok.injEq] at hs; obtain ⟨-, -, rfl⟩ := hs
      exact ⟨(move_bal hm self).2.1 rfl (Ne.symm hr), (move_bal hm receiver).1 rfl hr⟩
    · cases hs

/-! ## Finite histories -/

/-- The actions a history may take: every account is listed in `K`, and the vault is not the caller. -/
def Admitted (self : Nat) (K : List Nat) : Action → Prop
  | .vault caller op => caller ≠ self ∧ ∀ a ∈ (Request.op op).accounts caller, a ∈ K
  | .asset caller m => caller ≠ self ∧ ∀ a ∈ Spec.Ledger.accounts caller m, a ∈ K

theorem fresh_inv {self asset : Nat} {K : List Nat} {L : Ledger} (hL : Proof.Ledger.Inv K L)
    (ha : ∀ s, L.allow self s = 0) : Inv self K (fresh asset L) :=
  ⟨hL, sumK_zero K, fun _ _ => rfl, Nat.zero_le _, Nat.le_refl _, fun _ => rfl, Nat.zero_le _, ha⟩

theorem op_accounts {self caller : Nat} {K : List Nat} {w : World} (hself : self ∈ K) {op : Op}
    (h : ∀ a ∈ (Request.op op).accounts caller, a ∈ K) :
    ∀ a ∈ Spec.Ledger.accounts self (op.method self caller w), a ∈ K := by
  cases op <;>
    simp only [Request.accounts, Op.method, Spec.Ledger.accounts, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h ⊢ <;> simp_all

/-- The surplus: assets the vault holds beyond those it counts. -/
def surplus (self : Nat) (w : World) : Nat := w.ledger.bal self - w.managed

theorem step_inv {self caller : Nat} {K : List Nat} {w : World} {op : Op} {o : Outcome}
    (hI : Inv self K w) (hself : self ∈ K) (hA : Admitted self K (.vault caller op))
    (h : Spec.Vault.step self caller w op = some o) :
    Inv self K o.world ∧ surplus self w ≤ surplus self o.world := by
  have hmoved := asset_moved h hA.1
  obtain ⟨ha, r, evs, L, hs, rfl⟩ := step_some h
  have hL : Proof.Ledger.Inv K L := by
    have := Proof.Ledger.step_inv hI.ledger self 0 (op.method self caller w) (op_accounts hself hA.2)
    rwa [hs] at this
  have hal := own_call_allow hs hA.1 hI.allow
  have hback := hI.backed
  cases op with
  | deposit assets receiver =>
    obtain ⟨s, hret, hbal, -, hm, ht, hsh, hsh'⟩ := hmoved
    simp only [Op.settle, List.cons.injEq, and_true] at hret
    have hrK : receiver ∈ K := hA.2 receiver (by simp [Request.accounts])
    have hsle : previewDeposit w assets ≤ assets := down_le hI.rate
    have hsum := sumK_upd w.shares (w.shares receiver + previewDeposit w assets) hrK hI.ledger.nodup
    have := hI.sum; have := hI.rate; have := ha.2.2.1
    have hcap := ha.2.2.2.1
    refine ⟨⟨hL, ?_, ?_, ?_, ?_, ?_, hcap, hal⟩, ?_⟩
    · simp only [Op.settle]; omega
    · intro a hna
      have : a ≠ receiver := fun e => hna (e ▸ hrK)
      simp only [Op.settle, upd_other _ _ this]; exact hI.outside a hna
    · simp only [Op.settle] at hbal ⊢; omega
    · simp only [Op.settle]; omega
    · simp only [Op.settle]; omega
    · simp only [surplus, Op.settle] at hbal ⊢; omega
  | redeem shares receiver owner =>
    obtain ⟨a, hret, hbal, hm, ht, hsh, hsh'⟩ := hmoved
    have hoK : owner ∈ K := hA.2 owner (by simp [Request.accounts])
    have hle : shares ≤ w.shares owner := ha.2
    have hot := hI.owned_le owner
    have hpay : previewRedeem w shares ≤ w.managed := redeem_le (by omega) hI.empty
    have hrate := redeem_rate (s := shares) (by omega) hI.rate hI.empty
    have hsum := sumK_upd w.shares (w.shares owner - shares) hoK hI.ledger.nodup
    have := hI.sum; have := hI.cap
    have hbal' : w.ledger.bal self ≤ L.bal self + previewRedeem w shares := by
      by_cases hr : receiver = self
      · subst hr
        unfold Op.method at hs
        ledger_step hs
        split at hs
        · next L₁ hm' =>
          simp only [Result.ok.injEq] at hs; obtain ⟨-, -, rfl⟩ := hs
          unfold move at hm'; split at hm'
          · cases hm'
          · simp at hm'; subst hm'; omega
        · cases hs
      · simp only [Op.settle, List.cons.injEq, and_true] at hret
        have := (hbal hr).1
        simp only [Op.settle] at this
        omega
    refine ⟨⟨hL, ?_, ?_, ?_, hrate, ?_, ?_, hal⟩, ?_⟩
    · simp only [Op.settle]; omega
    · intro b hnb
      have : b ≠ owner := fun e => hnb (e ▸ hoK)
      simp only [Op.settle, upd_other _ _ this]; exact hI.outside b hnb
    · simp only [Op.settle]; omega
    · simp only [Op.settle, previewRedeem]
      intro h0
      have hst : shares = w.total := by omega
      by_cases h00 : w.total = 0
      · rw [hI.empty h00]; omega
      · subst hst
        unfold down
        rw [if_neg h00, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h00)]; omega
    · simp only [Op.settle]; omega
    · simp only [surplus, Op.settle]; omega
  | donate assets =>
    obtain ⟨-, hbal, -, hm, ht, hsh⟩ := hmoved
    have := hI.rate; have hcap := ha.2; have h0 := ha.1
    refine ⟨⟨hL, hI.sum, hI.outside, ?_, ?_, fun h => absurd h h0, hcap, hal⟩, ?_⟩
    · simp only [Op.settle] at hbal ⊢; omega
    · simp only [Op.settle]; omega
    · simp only [surplus, Op.settle] at hbal ⊢; omega

theorem asset_inv {self caller : Nat} {K : List Nat} {w : World} {m : Method} (hI : Inv self K w)
    (hA : Admitted self K (.asset caller m)) :
    Inv self K ((Action.asset caller m).next self w) ∧
      surplus self w ≤ surplus self ((Action.asset caller m).next self w) := by
  have hL := Proof.Ledger.step_inv hI.ledger caller 0 m hA.2
  simp only [Action.next, surplus]
  cases hs : Spec.Ledger.step w.ledger caller 0 m with
  | revert => exact ⟨hI, Nat.le_refl _⟩
  | ok r evs L =>
    rw [hs] at hL
    have hf := foreign_call hs hA.1 hI.allow
    exact ⟨⟨hL, hI.sum, hI.outside, Nat.le_trans hI.backed hf.1, hI.rate, hI.empty, hI.cap, hf.2⟩,
      Nat.sub_le_sub_right hf.1 _⟩

theorem next_inv {self : Nat} {K : List Nat} {w : World} {a : Action} (hI : Inv self K w)
    (hself : self ∈ K) (hA : Admitted self K a) :
    Inv self K (a.next self w) ∧ surplus self w ≤ surplus self (a.next self w) := by
  cases a with
  | asset caller m => exact asset_inv hI hA
  | vault caller op =>
    simp only [Action.next]
    split
    · next o h => exact step_inv hI hself hA h
    · exact ⟨hI, Nat.le_refl _⟩

/-- **Accounting over every finite admitted history.** The share supply stays the sum of the holders'
shares, within `totalAssets`, within the vault's asset balance; and the assets the vault holds but
does not count never fall, so no operation pays them out. -/
theorem accounting {self : Nat} {K : List Nat} {w : World} {acts : List Action} (hI : Inv self K w)
    (hself : self ∈ K) (hA : ∀ a ∈ acts, Admitted self K a) :
    Inv self K (Spec.Vault.run self w acts) ∧ surplus self w ≤ surplus self (Spec.Vault.run self w acts) := by
  induction acts generalizing w with
  | nil => exact ⟨hI, Nat.le_refl _⟩
  | cons a rest ih =>
    have h1 := next_inv hI hself (hA a (List.mem_cons_self ..))
    have h2 := ih h1.1 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
    exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩

/-- An action that sends no asset to the vault outside `deposit` and `donate`. -/
def Counted (self : Nat) : Action → Prop
  | .vault _ (.redeem _ receiver _) => receiver ≠ self
  | .vault _ _ => True
  | .asset caller m => self ∉ moves caller m

/-- **Exact backing.** While nobody sends assets straight to the vault, `totalAssets` is exactly the
vault's asset balance. -/
theorem accounting_exact {self : Nat} {K : List Nat} {w : World} {acts : List Action} (hI : Inv self K w)
    (hself : self ∈ K) (hA : ∀ a ∈ acts, Admitted self K a) (hC : ∀ a ∈ acts, Counted self a)
    (h0 : w.managed = w.ledger.bal self) :
    (Spec.Vault.run self w acts).managed = (Spec.Vault.run self w acts).ledger.bal self := by
  induction acts generalizing w with
  | nil => exact h0
  | cons a rest ih =>
    have hAa := hA a (List.mem_cons_self ..)
    refine ih (next_inv hI hself hAa).1 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
      (fun b hb => hC b (List.mem_cons_of_mem _ hb)) ?_
    have hCa := hC a (List.mem_cons_self ..)
    cases a with
    | asset caller m =>
      simp only [Action.next]
      cases hs : Spec.Ledger.step w.ledger caller 0 m with
      | revert => exact h0
      | ok r evs L => simp only [Result.next]; rw [step_bal_frame hs hCa]; exact h0
    | vault caller op =>
      simp only [Action.next]
      split
      · next o h =>
        have hm := asset_moved h hAa.1
        have hret := (step_some h).1
        cases op with
        | deposit => obtain ⟨s, -, hb, -, hm, -⟩ := hm; rw [hb, hm, h0]
        | donate => obtain ⟨-, hb, -, hm, -⟩ := hm; rw [hb, hm, h0]
        | redeem => obtain ⟨s, -, hb, hm, -⟩ := hm; have := (hb hCa).1; omega
      · exact h0

/-- **Redemption is always available.** Whoever owns shares can redeem them to any listed account. -/
theorem redeem_succeeds {self caller shares receiver : Nat} {K : List Nat} {w : World} (hI : Inv self K w)
    (hself : self ∈ K) (h0 : self ≠ 0) (hr0 : receiver ≠ 0) (hrK : receiver ∈ K)
    (hs : shares ≤ w.shares caller) :
    (Spec.Vault.step self caller w (.redeem shares receiver caller)).isSome := by
  rw [step_isSome]
  refine ⟨⟨rfl, hs⟩, ?_⟩
  have hot := hI.owned_le caller
  have hpay : previewRedeem w shares ≤ w.ledger.bal self :=
    Nat.le_trans (redeem_le (by omega) hI.empty) hI.backed
  simp only [Op.method, Spec.Ledger.step, ne_eq, not_true_eq_false, if_false]
  unfold move
  rw [if_neg (by omega)]
  by_cases h : self = receiver
  · simp [h]
  · have := credit_fits hI.ledger hself hrK h hpay
    rw [if_neg h, if_neg (by omega)]; simp

/-- **The last redemption** pays every counted asset and leaves no share and no counted asset. -/
theorem last_redemption {self caller receiver : Nat} {K : List Nat} {w : World} {o : Outcome}
    (hI : Inv self K w) (hall : w.shares caller = w.total)
    (h : Spec.Vault.step self caller w (.redeem (w.shares caller) receiver caller) = some o) :
    o.ret = [w.managed] ∧ o.world.managed = 0 ∧ o.world.total = 0 ∧ ∀ a, o.world.shares a = 0 := by
  obtain ⟨ha, r, evs, L, hs, rfl⟩ := step_some h
  have hp : previewRedeem w (w.shares caller) = w.managed := by
    rw [hall]; unfold previewRedeem down
    split
    · next h0 => rw [h0, hI.empty h0]
    · next h0 => exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)
  refine ⟨by simp [Op.settle, hp], by simp [Op.settle, hp], by simp [Op.settle, hall], fun a => ?_⟩
  by_cases hac : a = caller
  · subst hac; simp [Op.settle, upd_self]
  · simp only [Op.settle, upd_other _ _ hac]
    by_cases haK : a ∈ K
    · by_cases hcK : caller ∈ K
      · have := two_le_sumK w.shares hcK haK (Ne.symm hac) hI.ledger.nodup
        rw [hI.sum] at this; omega
      · have h0 : w.total = 0 := by rw [← hall]; exact hI.outside caller hcK
        have := hI.owned_le a; omega
    · exact hI.outside a haK

/-! ## The milestone's rate -/

/-- At three assets for two shares, four assets buy two shares, not three. Rounding up gives three. -/
theorem example_three_for_two : down 4 2 3 = 2 ∧ up 4 2 3 = 3 ∧ down 2 3 2 = 3 := by decide

end BarchanVerify.Proof.Vault

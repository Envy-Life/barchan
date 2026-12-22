import BarchanVerify.Proof.PoolFns

/-!
# The pool's liquidity internal functions

One single-pass lemma per internal liquidity function in `Runtimes.pool`, in continuation form over
`XP`: from the function's entry with its arguments on the stack, the frame continues at the return
address with the results when its Rattle precondition holds, or reverts otherwise.
-/

namespace BarchanVerify.Proof.PoolLiqFns

open Evm XStep XGo Word PoolArith PoolFns

/-- Entries of `mul_add` and the eight liquidity internal functions. -/
def liqStops : List Nat :=
  [0x0a54, 0x0ec8, 0x0f1c, 0x0f3d, 0x0fc5, 0x10de, 0x114d, 0x1256, 0x12c7]

/-- Step the pool runtime until every path halts or reaches `mul_add`, a liquidity internal
function entry, or a call. -/
syntax "lgo" (" [" term,* "]")? (" using " tactic)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| lgo $[[$ts,*]]? $[using $rev]?) =>
    xgoCore `BarchanVerify.Proof.PoolDecode liqStops ((ts.map (·.getElems)).getD #[]) rev

set_option maxRecDepth 100000
-- The limb bounds are used by `omega` inside the tactics, which the linter does not see.
set_option linter.unusedVariables false

/-! ## `seed` (0x0ec8)

`fn_seed(al, ah, bl, bh)` checks that both initial deposit amounts are positive and at most `CAP`,
and returns the minted shares `(al, 0)`. -/

/-- The precondition `seed` checks, over the limbs. -/
def SeedPre (al ah bl bh : Nat) : Prop :=
  ah = 0 ∧ bh = 0 ∧ al ≤ CAP ∧ bl ≤ CAP ∧ 0 < al ∧ 0 < bl

/-- `seed` at a call site: continue with its results, or revert. -/
theorem seed_fn_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {al ah bl bh : Nat} (hal : al < 2 ^ 128) (hah : ah < 2 ^ 128)
    (hbl : bl < 2 ^ 128) (hbh : bh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : SeedPre al ah bl bh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W al :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ SeedPre al ah bl bh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 200)
      ⟨⟨0x0ec8, W al :: W ah :: W bl :: W bh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold SeedPre CAP; omega))
  all_goals (have k := k_ok (by unfold SeedPre CAP; omega); xhand)

/-! ## `capped` (0x0f1c)

`fn_capped(al, ah)` checks that the amount is at most `CAP` and returns `(al, 0)`. -/

/-- The precondition `capped` checks, over the limbs. -/
def CappedPre (al ah : Nat) : Prop :=
  ah = 0 ∧ al ≤ CAP

/-- `capped` at a call site: continue with its results, or revert. -/
theorem capped_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {al ah : Nat} (hal : al < 2 ^ 128) (hah : ah < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : CappedPre al ah →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W al :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ CappedPre al ah → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 100)
      ⟨⟨0x0f1c, W al :: W ah :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold CappedPre CAP; omega))
  all_goals (have k := k_ok (by unfold CappedPre CAP; omega); xhand)

/-! ## `join_terms` (0x0f3d)

`fn_join_terms(tl, th, sl, sh, rl, rh)` checks the total shares `t`, new shares `s` and reserve `r`,
and returns the numerator `s·r + t − 1` as two limbs and the denominator `t`. -/

/-- The precondition `join_terms` checks, over the limbs. -/
def JoinTermsPre (tl th sl sh rl rh : Nat) : Prop :=
  th = 0 ∧ sh = 0 ∧ rh = 0 ∧ tl + sl ≤ CAP ∧ rl ≤ CAP ∧ 0 < sl ∧ 0 < tl

/-- `join_terms` at a call site: continue with its results, or revert. -/
theorem join_terms_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th sl sh rl rh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128) (hsl : sl < 2 ^ 128)
    (hsh : sh < 2 ^ 128) (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : JoinTermsPre tl th sl sh rl rh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W tl :: W ((sl * rl + tl - 1) / 2 ^ 128) ::
        W ((sl * rl + tl - 1) % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ JoinTermsPre tl th sl sh rl rh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 500)
      ⟨⟨0x0f3d, W tl :: W th :: W sl :: W sh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold JoinTermsPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo using (exact k_rev (by unfold JoinTermsPre CAP; omega))
  all_goals
    have hnum : sl * rl + (tl - 1) = sl * rl + tl - 1 := by omega
    have k := k_ok (by unfold JoinTermsPre CAP; omega)
    try rw [hnum]
    xhand

/-! ## `join_cost` (0x0fc5)

`fn_join_cost(tl, th, sl, sh, rl, rh, ml, mh, ql, qh, el, eh)` checks the certificate `(q, e)` of
`⌈s·r / t⌉` and the maximum `m`, and returns `(q, 0, r + q, 0)`. -/

/-- The precondition `join_cost` checks, over the limbs. -/
def JoinCostPre (tl th sl sh rl rh ml mh ql qh el eh : Nat) : Prop :=
  th = 0 ∧ sh = 0 ∧ rh = 0 ∧ qh = 0 ∧ eh = 0 ∧ tl + sl ≤ CAP ∧ rl + ql ≤ CAP ∧
    0 < sl ∧ 0 < tl ∧ el < tl ∧ ql * tl + el = sl * rl + tl - 1 ∧ (mh = 0 → ql ≤ ml)

private theorem eq_zero_ite_eq_zero {a : Nat} (ha : a < 2 ^ 256) :
    ((if (0#256 : Word) = (if (0#256 : Word) = W a then (1 : Word) else 0) then (1 : Word) else 0) = 0) =
      (a = 0) := by
  by_cases h : a = 0
  · subst h; simp [W]
  · have hne : ¬ ((0#256 : Word) = W a) := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [toNat_W ha] at this
      simp at this
      exact h this.symm
    simp [hne, h]

set_option maxHeartbeats 0 in
/-- `join_cost` at a call site: continue with its results, or revert. -/
theorem join_cost_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th sl sh rl rh ml mh ql qh el eh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128)
    (hsl : sl < 2 ^ 128) (hsh : sh < 2 ^ 128) (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    (hml : ml < 2 ^ 128) (hmh : mh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hel : el < 2 ^ 128) (heh : eh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : JoinCostPre tl th sl sh rl rh ml mh ql qh el eh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (rl + ql) :: W 0 :: W ql :: rest,
        mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ JoinCostPre tl th sl sh rl rh ml mh ql qh el eh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 1000) ⟨⟨0x0fc5, W tl :: W th :: W sl :: W sh :: W rl :: W rh ::
      W ml :: W mh :: W ql :: W qh :: W el :: W eh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have hq1 : ql * tl ≤ 340282366920938463463374607431768211455 * tl :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : sl * rl ≤ sl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  lgo [eq_zero_ite_eq_zero] using (exact k_rev (by unfold JoinCostPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo [eq_zero_ite_eq_zero] using (exact k_rev (by unfold JoinCostPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo [eq_zero_ite_eq_zero] using (exact k_rev (by unfold JoinCostPre CAP; omega))
  all_goals (have k := k_ok (by unfold JoinCostPre CAP; omega); xhand)

/-! ## `exit_terms` (0x10de)

`fn_exit_terms(tl, th, sl, sh, rl, rh)` checks the total shares `t`, burned shares `s` and reserve
`r`, and returns the numerator `s·r` as two limbs and the denominator `t`. -/

/-- The precondition `exit_terms` checks, over the limbs. -/
def ExitTermsPre (tl th sl sh rl rh : Nat) : Prop :=
  th = 0 ∧ sh = 0 ∧ rh = 0 ∧ tl ≤ CAP ∧ rl ≤ CAP ∧ 0 < sl ∧ sl ≤ tl

/-- `exit_terms` at a call site: continue with its results, or revert. -/
theorem exit_terms_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th sl sh rl rh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128) (hsl : sl < 2 ^ 128)
    (hsh : sh < 2 ^ 128) (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : ExitTermsPre tl th sl sh rl rh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W tl :: W (sl * rl / 2 ^ 128) ::
        W (sl * rl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ ExitTermsPre tl th sl sh rl rh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 500)
      ⟨⟨0x10de, W tl :: W th :: W sl :: W sh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold ExitTermsPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo using (exact k_rev (by unfold ExitTermsPre CAP; omega))
  all_goals (have k := k_ok (by unfold ExitTermsPre CAP; omega); xhand)

/-- `exit_terms` when its precondition is known to hold. -/
theorem exit_terms_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th sl sh rl rh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128) (hsl : sl < 2 ^ 128)
    (hsh : sh < 2 ^ 128) (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    (hpre : ExitTermsPre tl th sl sh rl rh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W 0 :: W tl :: W (sl * rl / 2 ^ 128) ::
      W (sl * rl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 500)
      ⟨⟨0x10de, W tl :: W th :: W sl :: W sh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p :=
  exit_terms_call htl hth hsl hsh hrl hrh hlen hret (fun _ => k) (fun h => absurd hpre h)

/-! ## `exit_payout` (0x114d)

`fn_exit_payout(tl, th, sl, sh, rl, rh, ml, mh, ql, qh, el, eh)` checks the certificate `(q, e)` of
`⌊s·r / t⌋` and the minimum `m`, and returns `(q, 0, r − q, 0)`. -/

/-- The precondition `exit_payout` checks, over the limbs. -/
def ExitPayoutPre (tl th sl sh rl rh ml mh ql qh el eh : Nat) : Prop :=
  th = 0 ∧ sh = 0 ∧ rh = 0 ∧ qh = 0 ∧ eh = 0 ∧ mh = 0 ∧ tl ≤ CAP ∧ rl ≤ CAP ∧
    0 < sl ∧ sl ≤ tl ∧ ql ≤ rl ∧ el < tl ∧ ql * tl + el = sl * rl ∧ 0 < ql ∧ ml ≤ ql

set_option maxHeartbeats 0 in
/-- `exit_payout` at a call site: continue with its results, or revert. -/
theorem exit_payout_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th sl sh rl rh ml mh ql qh el eh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128)
    (hsl : sl < 2 ^ 128) (hsh : sh < 2 ^ 128) (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    (hml : ml < 2 ^ 128) (hmh : mh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hel : el < 2 ^ 128) (heh : eh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : ExitPayoutPre tl th sl sh rl rh ml mh ql qh el eh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (rl - ql) :: W 0 :: W ql :: rest,
        mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ ExitPayoutPre tl th sl sh rl rh ml mh ql qh el eh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 1000) ⟨⟨0x114d, W tl :: W th :: W sl :: W sh :: W rl :: W rh ::
      W ml :: W mh :: W ql :: W qh :: W el :: W eh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have hq1 : ql * tl ≤ 340282366920938463463374607431768211455 * tl :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : sl * rl ≤ sl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  lgo using (exact k_rev (by unfold ExitPayoutPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo using (exact k_rev (by unfold ExitPayoutPre CAP; omega))
  all_goals try xcall mul_add_ok
  all_goals try lgo using (exact k_rev (by unfold ExitPayoutPre CAP; omega))
  all_goals (have k := k_ok (by unfold ExitPayoutPre CAP; omega); xhand)

/-! ## `credit_shares` (0x1256)

`fn_credit_shares(tl, th, ol, oh, sl, sh)` checks `o ≤ t` and `t + s ≤ CAP` and returns
`(t + s, 0, o + s, 0)`. -/

/-- The precondition `credit_shares` checks, over the limbs. -/
def CreditPre (tl th ol oh sl sh : Nat) : Prop :=
  th = 0 ∧ oh = 0 ∧ sh = 0 ∧ ol ≤ tl ∧ tl + sl ≤ CAP

/-- `credit_shares` at a call site: continue with its results, or revert. -/
theorem credit_shares_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th ol oh sl sh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128) (hol : ol < 2 ^ 128)
    (hoh : oh < 2 ^ 128) (hsl : sl < 2 ^ 128) (hsh : sh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : CreditPre tl th ol oh sl sh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (ol + sl) :: W 0 :: W (tl + sl) :: rest,
        mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ CreditPre tl th ol oh sl sh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 200)
      ⟨⟨0x1256, W tl :: W th :: W ol :: W oh :: W sl :: W sh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold CreditPre CAP; omega))
  all_goals (have k := k_ok (by unfold CreditPre CAP; omega); xhand)

/-! ## `debit_shares` (0x12c7)

`fn_debit_shares(tl, th, ol, oh, sl, sh)` checks `t ≤ CAP`, `o ≤ t`, `0 < s ≤ o` and returns
`(t − s, 0, o − s, 0)`. -/

/-- The precondition `debit_shares` checks, over the limbs. -/
def DebitPre (tl th ol oh sl sh : Nat) : Prop :=
  th = 0 ∧ oh = 0 ∧ sh = 0 ∧ tl ≤ CAP ∧ ol ≤ tl ∧ 0 < sl ∧ sl ≤ ol

/-- `debit_shares` at a call site: continue with its results, or revert. -/
theorem debit_shares_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {tl th ol oh sl sh : Nat} (htl : tl < 2 ^ 128) (hth : th < 2 ^ 128) (hol : ol < 2 ^ 128)
    (hoh : oh < 2 ^ 128) (hsl : sl < 2 ^ 128) (hsh : sh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : DebitPre tl th ol oh sl sh →
      XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (ol - sl) :: W 0 :: W (tl - sl) :: rest,
        mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ DebitPre tl th ol oh sl sh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 200)
      ⟨⟨0x12c7, W tl :: W th :: W ol :: W oh :: W sl :: W sh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  lgo using (exact k_rev (by unfold DebitPre CAP; omega))
  all_goals (have k := k_ok (by unfold DebitPre CAP; omega); xhand)

end BarchanVerify.Proof.PoolLiqFns

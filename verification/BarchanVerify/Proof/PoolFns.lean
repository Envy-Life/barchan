import BarchanVerify.Proof.XGo
import BarchanVerify.Proof.PoolDecode
import BarchanVerify.Proof.PoolArith

/-!
# The pool's internal functions

One lemma per outcome of each internal function a swap calls, in continuation form over `XP`: from
the function's entry with its arguments on the stack, the frame continues at the return address
with the results, or reverts. `mul_add` never reverts within its precondition. `swap_quote` and
`swap_settle` revert exactly when their Rattle preconditions fail, stated here over the limbs the
runtime passes (a 256-bit word as its low and high 128-bit limbs).
-/

namespace BarchanVerify.Proof.PoolFns

open Evm XStep XGo Word PoolArith

abbrev P : List UInt8 := Runtimes.pool
abbrev PD : List Nat := jumpdests Runtimes.pool

/-- Entries of `mul_add`, `swap_quote` and `swap_settle`. -/
def stops : List Nat := [0x0a54, 0x0c65, 0x0d40]

/-- Step the pool runtime until every path halts or reaches a function entry or a call. Facts in
brackets join the rewrites that normalise branch conditions; a tactic after `using` closes the
halts the stepper cannot. -/
syntax "pgo" (" [" term,* "]")? (" using " tactic)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| pgo $[[$ts,*]]? $[using $rev]?) =>
    xgoCore `BarchanVerify.Proof.PoolDecode stops ((ts.map (·.getElems)).getD #[]) rev

/-- A jump destination given as a literal word. -/
macro "xdest" : tactic =>
  `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; exact PoolDecode.dest_at rfl))

/-- At a function's entry: normalise the stack, apply the function's lemma and discharge its side
conditions; the continuations are left. Then put the literal return address into the goal. -/
macro "xcall " t:term : tactic =>
  `(tactic| (
    try xnorm
    apply $t <;> (try first | xlen | xdest | omega)
    all_goals try simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))

set_option maxRecDepth 100000
-- The limb bounds are used by `omega` inside the tactics, which the linter does not see.
set_option linter.unusedVariables false

/-! ## `mul_add` (0x0a54)

`fn_mul_add(a, b, c)` returns `a·b + c` as its high limb above its low limb, for operands below
`2^123`. -/

set_option maxHeartbeats 0 in
theorem mul_add_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {a b c : Nat} (ha : a < 2 ^ 123) (hb : b < 2 ^ 123) (hc : c < 2 ^ 123)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W ((a * b + c) / 2 ^ 128) :: W ((a * b + c) % 2 ^ 128) :: rest,
      mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 300) ⟨⟨0x0a54, W a :: W b :: W c :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have h00 : a % 18446744073709551616 * (b % 18446744073709551616) ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h01 : a % 18446744073709551616 * (b / 18446744073709551616) ≤ 18446744073709551615 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h10 : a / 18446744073709551616 * (b % 18446744073709551616) ≤ 576460752303423487 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h11 : a / 18446744073709551616 * (b / 18446744073709551616) ≤ 576460752303423487 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h01' : b / 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have hab := mul_split a b 18446744073709551616
  pgo
  all_goals xhand

/-! ## `swap_quote` (0x0c65)

`fn_swap_quote(xl, xh, yl, yh, dl, dh)` checks the reserves `x`, `y` and the input `d` and returns
the numerator `997·d·y` as two limbs and the denominator `1000·x + 997·d`. -/

/-- The precondition `swap_quote` checks, over the limbs. -/
def QuotePre (xl xh yl yh dl dh : Nat) : Prop :=
  xh = 0 ∧ yh = 0 ∧ dh = 0 ∧ xl + dl ≤ CAP ∧ yl ≤ CAP ∧ 0 < xl ∧ 0 < yl ∧ 0 < dl

set_option maxHeartbeats 0 in
theorem quote_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128) (hpre : QuotePre xl xh yl yh dl dh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (1000 * xl + 997 * dl) :: W (997 * dl * yl / 2 ^ 128) ::
      W (997 * dl * yl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 500)
      ⟨⟨0x0c65, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold QuotePre CAP at hpre
  pgo
  all_goals try xcall mul_add_ok
  all_goals try pgo
  all_goals xhand

set_option maxHeartbeats 0 in
theorem quote_revert {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128) (hpre : ¬ QuotePre xl xh yl yh dl dh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900)
    (hp : p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env 500
      ⟨⟨0x0c65, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold QuotePre CAP at hpre
  pgo
  all_goals exfalso; omega

/-- `swap_quote` at a call site: continue with its results, or revert. -/
theorem quote_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : QuotePre xl xh yl yh dl dh → XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (1000 * xl + 997 * dl) ::
      W (997 * dl * yl / 2 ^ 128) :: W (997 * dl * yl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ QuotePre xl xh yl yh dl dh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 500)
      ⟨⟨0x0c65, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  by_cases h : QuotePre xl xh yl yh dl dh
  · exact quote_ok hxl hxh hyl hyh hdl hdh h hlen hret (k_ok h)
  · exact (quote_revert hxl hxh hyl hyh hdl hdh h hlen (k_rev h)).mono (by omega)

/-! ## `swap_settle` (0x0d40)

`fn_swap_settle(xl, xh, yl, yh, dl, dh, ml, mh, ql, qh, rl, rh)` checks the certificate `(q, r)` of
`997·d·y / (1000·x + 997·d)` and the minimum `m`, and returns the output `q` and the new reserves
`x + d` and `y − q`. -/

/-- The precondition `swap_settle` checks, over the limbs. -/
def SettlePre (xl xh yl yh dl dh ml mh ql qh rl rh : Nat) : Prop :=
  xh = 0 ∧ yh = 0 ∧ dh = 0 ∧ qh = 0 ∧ rh = 0 ∧ mh = 0 ∧ xl + dl ≤ CAP ∧ yl ≤ CAP ∧ ql ≤ CAP ∧
    0 < xl ∧ 0 < yl ∧ 0 < dl ∧ rl < 1000 * xl + 997 * dl ∧
    ql * (1000 * xl + 997 * dl) + rl = 997 * dl * yl ∧ 0 < ql ∧ ml ≤ ql ∧ ql ≤ yl

set_option maxHeartbeats 0 in
theorem settle_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh ml mh ql qh rl rh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128)
    (hyl : yl < 2 ^ 128) (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    (hml : ml < 2 ^ 128) (hmh : mh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128) (hpre : SettlePre xl xh yl yh dl dh ml mh ql qh rl rh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (yl - ql) :: W 0 :: W (xl + dl) :: W 0 :: W ql :: rest,
      mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 1000) ⟨⟨0x0d40, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold SettlePre CAP at hpre
  have hq1 : ql * (997 * dl + 1000 * xl) ≤ 340282366920938463463374607431768211455 * (997 * dl + 1000 * xl) :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : 997 * dl * yl ≤ 997 * dl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  have hden : ql * (1000 * xl + 997 * dl) = ql * (997 * dl + 1000 * xl) := by rw [Nat.add_comm]
  pgo
  all_goals try xcall mul_add_ok
  all_goals try pgo
  all_goals try xcall mul_add_ok
  all_goals try pgo
  all_goals xhand

set_option maxHeartbeats 0 in
theorem settle_revert {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}
    {xl xh yl yh dl dh ml mh ql qh rl rh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128)
    (hyl : yl < 2 ^ 128) (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    (hml : ml < 2 ^ 128) (hmh : mh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128) (hpre : ¬ SettlePre xl xh yl yh dl dh ml mh ql qh rl rh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (hp : p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env 1000 ⟨⟨0x0d40, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold SettlePre CAP at hpre
  have hq1 : ql * (997 * dl + 1000 * xl) ≤ 340282366920938463463374607431768211455 * (997 * dl + 1000 * xl) :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : 997 * dl * yl ≤ 997 * dl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  have hden : ql * (1000 * xl + 997 * dl) = ql * (997 * dl + 1000 * xl) := by rw [Nat.add_comm]
  pgo
  all_goals try xcall mul_add_ok
  all_goals try pgo
  all_goals try xcall mul_add_ok
  all_goals try pgo
  all_goals exfalso; omega

/-- `swap_settle` at a call site: continue with its results, or revert. -/
theorem settle_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh ml mh ql qh rl rh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128)
    (hyl : yl < 2 ^ 128) (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    (hml : ml < 2 ^ 128) (hmh : mh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : SettlePre xl xh yl yh dl dh ml mh ql qh rl rh → XP P PD call env M ⟨⟨ret.toNat,
      W 0 :: W (yl - ql) :: W 0 :: W (xl + dl) :: W 0 :: W ql :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ SettlePre xl xh yl yh dl dh ml mh ql qh rl rh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 1000) ⟨⟨0x0d40, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  by_cases h : SettlePre xl xh yl yh dl dh ml mh ql qh rl rh
  · exact settle_ok hxl hxh hyl hyh hdl hdh hml hmh hql hqh hrl hrh h hlen hret (k_ok h)
  · exact (settle_revert hxl hxh hyl hyh hdl hdh hml hmh hql hqh hrl hrh h hlen hret (k_rev h)).mono
      (by omega)

end BarchanVerify.Proof.PoolFns

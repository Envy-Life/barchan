import BarchanVerify.Proof.XGo
import BarchanVerify.Proof.VaultDecode
import BarchanVerify.Proof.PoolArith

/-!
# The vault's internal functions

One lemma per internal function of `Runtimes.vault`, in continuation form over `XP`: from the
function's entry with its arguments on the stack, the frame continues at the return address with
the results when the function's Rattle precondition holds, and reverts otherwise. A 256-bit word is
passed as its low and high 128-bit limbs. `mul_add` never reverts within its precondition.
-/

namespace BarchanVerify.Proof.VaultFns

open Evm XStep XGo Word PoolArith

abbrev P : List UInt8 := Runtimes.vault
abbrev VD : List Nat := jumpdests Runtimes.vault

/-- `LOG3`, which `deposit` ends with. -/
theorem x_log3 {code : List UInt8} {dests : List Nat} {call : Call} {env : Env} {k pc pc' : Nat}
    {m : Memory} {σ : Storage} {l : List Log} {c : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}
    {a b t0 t1 t2 : Word} {r : List Word} (hd : decode code pc = .log 3) (hpc : pc + 1 = pc')
    (h : XP code dests call env k
      ⟨⟨pc', r, m, σ, l ++ [⟨call.address, [t0, t1, t2], readMemory m a.toNat b.toNat⟩]⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: t0 :: t1 :: t2 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

/-- `LOG4`, which `redeem` ends with. -/
theorem x_log4 {code : List UInt8} {dests : List Nat} {call : Call} {env : Env} {k pc pc' : Nat}
    {m : Memory} {σ : Storage} {l : List Log} {c : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}
    {a b t0 t1 t2 t3 : Word} {r : List Word} (hd : decode code pc = .log 4) (hpc : pc + 1 = pc')
    (h : XP code dests call env k
      ⟨⟨pc', r, m, σ, l ++ [⟨call.address, [t0, t1, t2, t3], readMemory m a.toNat b.toNat⟩]⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: t0 :: t1 :: t2 :: t3 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

/-- Entries of `mul_add`, `conversion_terms`, `floor`, `increase`, `decrease` and `map_slot`. -/
def stops : List Nat := [0x064c, 0x085d, 0x08ee, 0x0988, 0x09c9, 0x0a5d]

/-- Step the vault runtime until every path halts or reaches a function entry or a call. Facts in
brackets join the rewrites that normalise branch conditions; a tactic after `using` closes the
halts the stepper cannot. -/
syntax "vgo" (" [" term,* "]")? (" using " tactic)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| vgo $[[$ts,*]]? $[using $rev]?) =>
    xgoCore `BarchanVerify.Proof.VaultDecode stops ((ts.map (·.getElems)).getD #[]) rev

/-- A jump destination given as a literal word. -/
macro "vdest" : tactic =>
  `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; exact VaultDecode.dest_at rfl))

/-- At a function's entry: normalise the stack, apply the function's lemma and discharge its side
conditions; the continuations are left. Then put the literal return address into the goal. -/
macro "vcall " t:term : tactic =>
  `(tactic| (
    try xnorm
    apply $t <;> (try first | xlen | vdest | omega)
    all_goals try simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))

set_option maxRecDepth 100000
-- The limb bounds are used by `omega` inside the tactics, which the linter does not see.
set_option linter.unusedVariables false

variable {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
  {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat} {ret : Word} {rest : List Word}

/-! ## `mul_add` (0x064c): `a·b + c` as two limbs, for operands below `2^123` -/

set_option maxHeartbeats 0 in
theorem mul_add_ok {a b c : Nat} (ha : a < 2 ^ 123) (hb : b < 2 ^ 123) (hc : c < 2 ^ 123)
    (hlen : rest.length < 1000) (hret : ret.toNat ∈ VD)
    (k : XP P VD call env M ⟨⟨ret.toNat, W ((a * b + c) / 2 ^ 128) :: W ((a * b + c) % 2 ^ 128) :: rest,
      mem, st, logs⟩, cs, rd⟩ p) :
    XP P VD call env (M + 400) ⟨⟨0x064c, W a :: W b :: W c :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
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
  have h10' : b % 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h00' : b % 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h11' : b / 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have hab := mul_split a b 18446744073709551616
  vgo
  all_goals xhand

/-! ## `conversion_terms` (0x085d)

`fn_conversion_terms(x, n, d)` checks the three amounts and returns the numerator `x·n` and
denominator `d` of a conversion, or `x` over `1` when `d` is zero. -/

/-- The precondition `conversion_terms` checks, over the limbs. -/
def TermsPre (xl xh nl nh dl dh : Nat) : Prop :=
  xh = 0 ∧ nh = 0 ∧ dh = 0 ∧ xl ≤ CAP ∧ nl ≤ CAP ∧ dl ≤ CAP

/-- The numerator and the denominator of a conversion. -/
def num (x n d : Nat) : Nat := x * (if d = 0 then 1 else n)
def den (d : Nat) : Nat := if d = 0 then 1 else d

set_option maxHeartbeats 0 in
theorem terms_call {xl xh nl nh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hnl : nl < 2 ^ 128)
    (hnh : nh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    (hlen : rest.length < 900) (hret : ret.toNat ∈ VD)
    (k_ok : TermsPre xl xh nl nh dl dh → XP P VD call env M ⟨⟨ret.toNat, W 0 :: W (den dl) ::
      W (num xl nl dl / 2 ^ 128) :: W (num xl nl dl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ TermsPre xl xh nl nh dl dh → p ⟨.revert [], st, logs, cs⟩) :
    XP P VD call env (M + 600)
      ⟨⟨0x085d, W xl :: W xh :: W nl :: W nh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  by_cases h0 : dl = 0
  · subst h0
    vgo using (exact k_rev (by unfold TermsPre CAP; omega))
    all_goals try vcall mul_add_ok
    all_goals try vgo using (exact k_rev (by unfold TermsPre CAP; omega))
    all_goals
      have k := k_ok (by unfold TermsPre CAP; omega)
      simp only [num, den, if_true] at k
      xhand
  · vgo using (exact k_rev (by unfold TermsPre CAP; omega))
    all_goals try vcall mul_add_ok
    all_goals try vgo using (exact k_rev (by unfold TermsPre CAP; omega))
    all_goals
      have k := k_ok (by unfold TermsPre CAP; omega)
      simp only [num, den, if_neg h0] at k
      xhand

/-! ## `floor` (0x08ee)

`fn_floor(n, d, q, r)` checks the certificate `q·d + r = n`, `r < d` and returns `q`. -/

/-- The precondition `floor` checks, over the limbs. -/
def FloorPre (nl nh dl dh ql qh rl rh : Nat) : Prop :=
  dh = 0 ∧ qh = 0 ∧ rh = 0 ∧ dl ≤ CAP ∧ ql ≤ CAP ∧ rl < dl ∧
    nl = (ql * dl + rl) % 2 ^ 128 ∧ nh = (ql * dl + rl) / 2 ^ 128

set_option maxHeartbeats 0 in
theorem floor_call {nl nh dl dh ql qh rl rh : Nat} (hnl : nl < 2 ^ 128) (hnh : nh < 2 ^ 128)
    (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128) (hql : ql < 2 ^ 128) (hqh : qh < 2 ^ 128)
    (hrl : rl < 2 ^ 128) (hrh : rh < 2 ^ 128) (hlen : rest.length < 900) (hret : ret.toNat ∈ VD)
    (k_ok : FloorPre nl nh dl dh ql qh rl rh →
      XP P VD call env M ⟨⟨ret.toNat, W 0 :: W ql :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ FloorPre nl nh dl dh ql qh rl rh → p ⟨.revert [], st, logs, cs⟩) :
    XP P VD call env (M + 600) ⟨⟨0x08ee, W nl :: W nh :: W dl :: W dh :: W ql :: W qh :: W rl :: W rh ::
      ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have hq1 : ql * dl ≤ 340282366920938463463374607431768211455 * dl := Nat.mul_le_mul_right _ (by omega)
  vgo using (exact k_rev (by unfold FloorPre CAP; omega))
  all_goals try vcall mul_add_ok
  all_goals try vgo using (exact k_rev (by unfold FloorPre CAP; omega))
  all_goals (have k := k_ok (by unfold FloorPre CAP; omega); xhand)

/-! ## `increase` (0x0988) and `decrease` (0x09c9): checked, capped sums and differences -/

/-- The precondition `increase` checks, over the limbs. -/
def IncreasePre (al ah bl bh : Nat) : Prop := ah = 0 ∧ bh = 0 ∧ al + bl ≤ CAP

theorem increase_call {al ah bl bh : Nat} (hal : al < 2 ^ 128) (hah : ah < 2 ^ 128) (hbl : bl < 2 ^ 128)
    (hbh : bh < 2 ^ 128) (hlen : rest.length < 900) (hret : ret.toNat ∈ VD)
    (k_ok : IncreasePre al ah bl bh →
      XP P VD call env M ⟨⟨ret.toNat, W 0 :: W (al + bl) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ IncreasePre al ah bl bh → p ⟨.revert [], st, logs, cs⟩) :
    XP P VD call env (M + 100)
      ⟨⟨0x0988, W al :: W ah :: W bl :: W bh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  vgo using (exact k_rev (by unfold IncreasePre CAP; omega))
  all_goals (have k := k_ok (by unfold IncreasePre CAP; omega); xhand)

/-- The precondition `decrease` checks, over the limbs. -/
def DecreasePre (al ah bl bh : Nat) : Prop := ah = 0 ∧ bh = 0 ∧ al ≤ CAP ∧ bl ≤ al

theorem decrease_call {al ah bl bh : Nat} (hal : al < 2 ^ 128) (hah : ah < 2 ^ 128) (hbl : bl < 2 ^ 128)
    (hbh : bh < 2 ^ 128) (hlen : rest.length < 900) (hret : ret.toNat ∈ VD)
    (k_ok : DecreasePre al ah bl bh →
      XP P VD call env M ⟨⟨ret.toNat, W 0 :: W (al - bl) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ DecreasePre al ah bl bh → p ⟨.revert [], st, logs, cs⟩) :
    XP P VD call env (M + 100)
      ⟨⟨0x09c9, W al :: W ah :: W bl :: W bh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  vgo using (exact k_rev (by unfold DecreasePre CAP; omega))
  all_goals (have k := k_ok (by unfold DecreasePre CAP; omega); xhand)

end BarchanVerify.Proof.VaultFns

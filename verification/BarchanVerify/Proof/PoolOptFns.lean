import BarchanVerify.Proof.XGo
import BarchanVerify.Proof.PoolOptDecode
import BarchanVerify.Proof.PoolArith
import BarchanVerify.Proof.PoolFns

/-!
# The optimized pool's internal swap functions (RFC 0026)

Continuation lemmas for the internal helpers of `Runtimes.poolOpt` reached by `swapXForY` and
`swapYForX`:
* `mul_zero` (`0x07fd`, specialized `mul_add(a, b, 0)` using `ADDMOD` with `2^64`),
* `mul_add` (`0x08ff`, general `a·b + c` using `ADDMOD` with `2^64`),
* `swap_quote` (`0x0a3a`),
* `swap_settle` (`0x0adf`).
-/

namespace BarchanVerify.Proof.PoolOptFns

open Evm XStep XGo Word PoolArith PoolFns

abbrev P : List UInt8 := Runtimes.poolOpt
abbrev PD : List Nat := jumpdests Runtimes.poolOpt

/-- Entries of `mul_zero`, `mul_add`, `swap_quote` and `swap_settle`. -/
def stops : List Nat := [0x07fd, 0x08ff, 0x0a3a, 0x0adf]

set_option maxRecDepth 100000

private theorem byteAt_append_right {a b : List UInt8} {i : Nat} (h : a.length ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.length) := by
  simp only [byteAt, List.getD, List.getElem?_append_right h]

/-- Bytes from offset `0x0e00` on are those of the last chunk, which ends in the event topics. -/
theorem byteAt_chunk7 (i : Nat) : byteAt P (0x0e00 + i) = byteAt Runtimes.poolOptChunk7 i := by
  have h0 : Runtimes.poolOptChunk0.length = 512 := rfl
  have h1 : Runtimes.poolOptChunk1.length = 512 := rfl
  have h2 : Runtimes.poolOptChunk2.length = 512 := rfl
  have h3 : Runtimes.poolOptChunk3.length = 512 := rfl
  have h4 : Runtimes.poolOptChunk4.length = 512 := rfl
  have h5 : Runtimes.poolOptChunk5.length = 512 := rfl
  have h6 : Runtimes.poolOptChunk6.length = 512 := rfl
  unfold P Runtimes.poolOpt
  rw [byteAt_append_right (by omega), h0,
      byteAt_append_right (by omega), h1,
      byteAt_append_right (by omega), h2,
      byteAt_append_right (by omega), h3,
      byteAt_append_right (by omega), h4,
      byteAt_append_right (by omega), h5,
      byteAt_append_right (by omega), h6]
  congr 1; omega

set_option maxHeartbeats 0 in
/-- Trailing 32-byte `Swap` event topic read by `CODECOPY(0, 0x0fa8, 32)`. -/
theorem swapTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt P (0x0fa8 + i))) =
      W 0xcc65e4d9060ece2ecf63011ac580550b04c8daeba63fac4dfe8669353cd88859 := by
  have h : ∀ i, byteAt P (0x0fa8 + i) = byteAt Runtimes.poolOptChunk7 (0x01a8 + i) := fun i => by
    rw [← byteAt_chunk7, ← Nat.add_assoc]
  simp only [h]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The 32-byte `Deposit` event topic read by `CODECOPY(0, 0x0f88, 32)`. -/
theorem depositTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt P (0x0f88 + i))) =
      W 0x36af321ec8d3c75236829c5317affd40ddb308863a1236d2d277a4025cccee1e := by
  have h : ∀ i, byteAt P (0x0f88 + i) = byteAt Runtimes.poolOptChunk7 (0x0188 + i) := fun i => by
    rw [← byteAt_chunk7, ← Nat.add_assoc]
  simp only [h]
  decide +kernel

syntax "pgo_opt" (" [" term,* "]")? (" using " tactic)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| pgo_opt $[[$ts,*]]? $[using $rev]?) =>
    xgoCore `BarchanVerify.Proof.PoolOptDecode stops ((ts.map (·.getElems)).getD #[]) rev

macro "xdest_opt" : tactic =>
  `(tactic| (simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; exact PoolOptDecode.dest_at rfl))

macro "xcall_opt " t:term : tactic =>
  `(tactic| (
    try xnorm
    apply $t <;> (try first | xlen | xdest_opt | omega)
    all_goals try simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))

set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## `mul_zero` (0x07fd)

Specialized `fn_mul_add(a, b, 0)` returning `a·b` as its high limb above its low limb, for
operands below `2^123`. Uses `ADDMOD` with modulus `2^64` at `0x08d4` and `0x08d6`. -/

set_option maxHeartbeats 0 in
theorem mul_zero_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {a b : Nat} (ha : a < 2 ^ 123) (hb : b < 2 ^ 123)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W ((a * b) / 2 ^ 128) :: W ((a * b) % 2 ^ 128) :: rest,
      mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 300) ⟨⟨0x07fd, W a :: W b :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have h00 : a % 18446744073709551616 * (b % 18446744073709551616) ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h01 : a % 18446744073709551616 * (b / 18446744073709551616) ≤ 18446744073709551615 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h10 : a / 18446744073709551616 * (b % 18446744073709551616) ≤ 576460752303423487 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h11 : a / 18446744073709551616 * (b / 18446744073709551616) ≤ 576460752303423487 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h00' : b % 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h01' : b / 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have h10' : b % 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h11' : b / 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have hba : b * a = a * b := Nat.mul_comm b a
  have hab := mul_split a b 18446744073709551616
  pgo_opt
  all_goals xhand

/-! ## `mul_add` (0x08ff)

General `fn_mul_add(a, b, c)` returning `a·b + c` as its high limb above its low limb, for
operands below `2^123`. Uses `ADDMOD` with modulus `2^64` at `0x0a0f` and `0x0a11`. -/

set_option maxHeartbeats 0 in
theorem mul_add_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {a b c : Nat} (ha : a < 2 ^ 123) (hb : b < 2 ^ 123) (hc : c < 2 ^ 123)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W ((a * b + c) / 2 ^ 128) :: W ((a * b + c) % 2 ^ 128) :: rest,
      mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 300) ⟨⟨0x08ff, W a :: W b :: W c :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  have h00 : a % 18446744073709551616 * (b % 18446744073709551616) ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h01 : a % 18446744073709551616 * (b / 18446744073709551616) ≤ 18446744073709551615 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h10 : a / 18446744073709551616 * (b % 18446744073709551616) ≤ 576460752303423487 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h11 : a / 18446744073709551616 * (b / 18446744073709551616) ≤ 576460752303423487 * 576460752303423487 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h00' : b % 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h01' : b / 18446744073709551616 * (a % 18446744073709551616) =
      a % 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have h10' : b % 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b % 18446744073709551616) := Nat.mul_comm _ _
  have h11' : b / 18446744073709551616 * (a / 18446744073709551616) =
      a / 18446744073709551616 * (b / 18446744073709551616) := Nat.mul_comm _ _
  have hba : b * a = a * b := Nat.mul_comm b a
  have hab := mul_split a b 18446744073709551616
  pgo_opt
  all_goals xhand

/-! ## `swap_quote` (0x0a3a) -/

set_option maxHeartbeats 0 in
theorem quote_ok {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128) (hpre : QuotePre xl xh yl yh dl dh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k : XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (1000 * xl + 997 * dl) :: W (997 * dl * yl / 2 ^ 128) ::
      W (997 * dl * yl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p) :
    XP P PD call env (M + 500)
      ⟨⟨0x0a3a, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold QuotePre CAP at hpre
  pgo_opt
  all_goals try xcall_opt mul_zero_ok
  all_goals try pgo_opt
  all_goals xhand

set_option maxHeartbeats 0 in
theorem quote_revert {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128) (hpre : ¬ QuotePre xl xh yl yh dl dh)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900)
    (hp : p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env 500
      ⟨⟨0x0a3a, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold QuotePre CAP at hpre
  pgo_opt
  all_goals exfalso; omega

theorem quote_call {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log}
    {cs : List CallRecord} {rd : List UInt8} {p : XFrame → Prop} {M : Nat}
    {xl xh yl yh dl dh : Nat} (hxl : xl < 2 ^ 128) (hxh : xh < 2 ^ 128) (hyl : yl < 2 ^ 128)
    (hyh : yh < 2 ^ 128) (hdl : dl < 2 ^ 128) (hdh : dh < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 900) (hret : ret.toNat ∈ PD)
    (k_ok : QuotePre xl xh yl yh dl dh → XP P PD call env M ⟨⟨ret.toNat, W 0 :: W (1000 * xl + 997 * dl) ::
      W (997 * dl * yl / 2 ^ 128) :: W (997 * dl * yl % 2 ^ 128) :: rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : ¬ QuotePre xl xh yl yh dl dh → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 500)
      ⟨⟨0x0a3a, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  by_cases h : QuotePre xl xh yl yh dl dh
  · exact quote_ok hxl hxh hyl hyh hdl hdh h hlen hret (k_ok h)
  · exact (quote_revert hxl hxh hyl hyh hdl hdh h hlen (k_rev h)).mono (by omega)

/-! ## `swap_settle` (0x0adf) -/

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
    XP P PD call env (M + 1000) ⟨⟨0x0adf, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold SettlePre CAP at hpre
  have hq1 : ql * (997 * dl + 1000 * xl) ≤ 340282366920938463463374607431768211455 * (997 * dl + 1000 * xl) :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : 997 * dl * yl ≤ 997 * dl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  have hden : ql * (1000 * xl + 997 * dl) = ql * (997 * dl + 1000 * xl) := by rw [Nat.add_comm]
  pgo_opt
  all_goals try xcall_opt mul_add_ok
  all_goals try pgo_opt
  all_goals try xcall_opt mul_zero_ok
  all_goals try pgo_opt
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
    XP P PD call env 1000 ⟨⟨0x0adf, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  unfold SettlePre CAP at hpre
  have hq1 : ql * (997 * dl + 1000 * xl) ≤ 340282366920938463463374607431768211455 * (997 * dl + 1000 * xl) :=
    Nat.mul_le_mul_right _ (by omega)
  have hn1 : 997 * dl * yl ≤ 997 * dl * 340282366920938463463374607431768211455 :=
    Nat.mul_le_mul_left _ (by omega)
  have hden : ql * (1000 * xl + 997 * dl) = ql * (997 * dl + 1000 * xl) := by rw [Nat.add_comm]
  pgo_opt
  all_goals try xcall_opt mul_add_ok
  all_goals try pgo_opt
  all_goals try xcall_opt mul_zero_ok
  all_goals try pgo_opt
  all_goals exfalso; omega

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
    XP P PD call env (M + 1000) ⟨⟨0x0adf, W xl :: W xh :: W yl :: W yh :: W dl :: W dh :: W ml :: W mh ::
      W ql :: W qh :: W rl :: W rh :: ret :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  by_cases h : SettlePre xl xh yl yh dl dh ml mh ql qh rl rh
  · exact settle_ok hxl hxh hyl hyh hdl hdh hml hmh hql hqh hrl hrh h hlen hret (k_ok h)
  · exact (settle_revert hxl hxh hyl hyh hdl hdh hml hmh hql hqh hrl hrh h hlen hret (k_rev h)).mono
      (by omega)

end BarchanVerify.Proof.PoolOptFns

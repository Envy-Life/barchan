import BarchanVerify.Proof.PoolOptDecode
import BarchanVerify.Proof.PoolSwap

/-!
# Stepping the optimized pool (RFC 0026, RFC 0032)

The optimized endpoints compute every amount inline over whole words and join their checks with `OR`,
so the only internal functions left are the two token calls. This file holds what a path through
`Runtimes.poolOpt` needs besides the instruction rules:
* `pgo_opt`, which steps until every path halts or reaches a token call,
* `pull_call` (`0x0596`, `transferFrom`) and `pay_call` (`0x0555`, `transfer`), each taken together with
  the caller's test that the token answered 1,
* `swapTopic_codecopy` and `depositTopic_codecopy`, the event topics the runtime copies from its end.
-/

namespace BarchanVerify.Proof.PoolOptFns

open Evm XStep XGo Word PoolArith PoolSwap

abbrev P : List UInt8 := Runtimes.poolOpt
abbrev PD : List Nat := jumpdests Runtimes.poolOpt

/-- Entries of `transfer` and `transferFrom`. -/
def stops : List Nat := [0x0555, 0x0596]

set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ## Event topics -/

private theorem byteAt_append_right {a b : List UInt8} {i : Nat} (h : a.length ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.length) := by
  simp only [byteAt, List.getD, List.getElem?_append_right h]

/-- Bytes from offset `0x0400` on are those of the last two chunks, which end in the event topics. -/
private theorem byteAt_tail (i : Nat) :
    byteAt P (0x0400 + i) = byteAt (Runtimes.poolOptChunk2 ++ Runtimes.poolOptChunk3) i := by
  have h0 : Runtimes.poolOptChunk0.length = 512 := rfl
  have h1 : Runtimes.poolOptChunk1.length = 512 := rfl
  unfold P Runtimes.poolOpt
  rw [byteAt_append_right (by omega), h0, byteAt_append_right (by omega), h1]
  congr 1; omega

/-- The 32-byte `Deposit` event topic read by `CODECOPY(0, 0x05e2, 32)`. -/
theorem depositTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt P (0x05e2 + i))) = W depositTopic := by
  have h : ∀ i, byteAt P (0x05e2 + i) =
      byteAt (Runtimes.poolOptChunk2 ++ Runtimes.poolOptChunk3) (0x01e2 + i) := fun i => by
    rw [← byteAt_tail, ← Nat.add_assoc]
  simp only [h]
  decide +kernel

/-- The 32-byte `Swap` event topic read by `CODECOPY(0, 0x0602, 32)`. -/
theorem swapTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt P (0x0602 + i))) = W swapTopic := by
  have h : ∀ i, byteAt P (0x0602 + i) =
      byteAt (Runtimes.poolOptChunk2 ++ Runtimes.poolOptChunk3) (0x0202 + i) := fun i => by
    rw [← byteAt_tail, ← Nat.add_assoc]
  simp only [h]
  decide +kernel

/-! ## Stepping -/

/-- Checks joined with `OR` pass when each of them does. -/
theorem or_eq_zero (a b : Word) : (a ||| b = 0#256) = (a = 0#256 ∧ b = 0#256) :=
  propext BitVec.or_eq_zero_iff

/-- `sub(n, 1)`, which solc writes as adding `2^256 - 1`. -/
theorem W_pred {n : Nat} (h0 : 0 < n) (hn : n < 2 ^ 256) :
    BitVec.ofNat 256 n + 115792089237316195423570985008687907853269984665640564039457584007913129639935#256 =
      BitVec.ofNat 256 (n - 1) := by
  rw [W_add_wrap hn (by decide) (by omega), show n + _ - 2 ^ 256 = n - 1 by omega]

/-- Step the optimized pool runtime until every path halts or reaches a token call. -/
syntax "pgo_opt" (" [" term,* "]")? (" using " tactic)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| pgo_opt $[[$ts,*]]? $[using $rev]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    xgoCore `BarchanVerify.Proof.PoolOptDecode stops (extra.push (← `(or_eq_zero))) rev

/-! ## Token calls -/

/-- The code at the return address `ret` of a token call: it reverts unless the word on top of the
stack is the 1 below it, and otherwise goes on at `next`. -/
structure Tested (ret next : Nat) : Prop where
  dest : ret ∈ PD
  lt : ret < 2 ^ 256
  jumpdest : decode P ret = .jumpdest
  sub : decode P (ret + 1) = .sub
  push : decode P (ret + 2) = .push 2 0x00a7#256
  jumpi : decode P (ret + 5) = .jumpi
  next : ret + 6 = next

/-- Answers a `Tested` goal from the decoded runtime. -/
macro "tested" : tactic => `(tactic| exact
  ⟨PoolOptDecode.dest_at rfl, by decide, PoolOptDecode.decode_at rfl, PoolOptDecode.decode_at rfl,
   PoolOptDecode.decode_at rfl, PoolOptDecode.decode_at rfl, rfl⟩)

variable {call : Call} {env : Env} {mem : Memory} {st : Storage} {logs : List Log} {cs : List CallRecord}
  {rd : List UInt8} {p : XFrame → Prop} {M ret next : Nat} {rest : List Word}

/-- The caller's test of the word a token call returned. -/
private theorem test_answer (ht : Tested ret next) (hlen : rest.length < 900) {v : Nat} (hv : v ≤ 1)
    (k_ok : v = 1 → XP P PD call env M ⟨⟨next, rest, mem, st, logs⟩, cs, rd⟩ p)
    (k_rev : v ≠ 1 → p ⟨.revert [], st, logs, cs⟩) :
    XP P PD call env (M + 20) ⟨⟨ret, W v :: W 1 :: rest, mem, st, logs⟩, cs, rd⟩ p := by
  obtain ⟨-, -, h0, h1, h2, h5, rfl⟩ := ht
  refine XP.mono (n := M + 8) ?_ (by omega)
  refine XStep.x_jumpdest h0 rfl (XStep.x_sub h1 rfl (XStep.x_push h2 rfl (by xlen)
    (XStep.x_jumpi h5 rfl (PoolOptDecode.dest_at (pc := 0x00a7) rfl) (by decide) ?_ ?_)))
  · intro h
    exact (k_ok (by xnorm at h; omega)).mono (by omega)
  · intro h
    have hv1 : v ≠ 1 := by xnorm at h; omega
    exact XP.mono (n := 4) (XStep.x_jumpdest (PoolOptDecode.decode_at rfl) rfl
      (XStep.x_push (PoolOptDecode.decode_at rfl) rfl (by omega) (XStep.x_dup1 (PoolOptDecode.decode_at rfl) rfl (by xlen)
        (XStep.x_revert (PoolOptDecode.decode_at rfl) (by omega) (k_rev hv1))))) (by omega)

set_option hygiene false in
/-- The body of a token call with record `r`: the test for code, `CALL` at `pc`, and the tests of the
answer in the function and at its return address. -/
macro "token_call" r:term:max pc:num next:num : tactic => `(tactic| (
  have hcs := hwf.1 cs (addr tok)
  have hret : (W ret).toNat ∈ PD := by rw [toNat_W ht.lt]; exact ht.dest
  unfold Answers at k_ok k_rev
  pgo_opt using exact k_code (by assumption)
  xnorm
  refine XStep.x_call (PoolOptDecode.decode_at (pc := $pc) rfl) (pc' := $next) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, pay_input, pay_rec, copyOut_zero]
  have hl := hwf.2 cs $r
  generalize env.call cs $r = r at *
  obtain ⟨v, hvlt, hv⟩ : ∃ v, v < 2 ^ 256 ∧ ofBytes r.data = W v := ⟨_, BitVec.isLt _, (ofNat_toNat _).symm⟩
  rw [hv, show (W v = 1) = (v = 1) from W_eq hvlt (by decide)] at k_ok k_rev
  pgo_opt [PoolMem.read_copyIn, hv] using (refine k_rev ?_ _; intro hC; first | omega | simp_all)
  rw [toNat_W ht.lt, if_pos ‹r.success = true›]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    PoolMem.read_copyIn _ _ ‹r.data.length = 32›, hv]
  exact (test_answer ht hlen ‹v ≤ 1› (fun h => k_ok ⟨by assumption, by assumption, by assumption, h⟩ _ _)
    (fun h => k_rev (fun hC => h hC.2.2.2) _)).mono (by omega)))

set_option maxHeartbeats 0 in
/-- `transferFrom(src, dst, amt)` on the token at `tok` and the caller's test of its answer: continue
when the token answers, or revert, before the call if there is no code and after it otherwise. -/
theorem pull_call (next : Nat) {tok amt : Nat} {src dst : Addr} (ht : Tested ret next) (hwf : EnvWF env)
    (htok : tok < 2 ^ 160) (hlen : rest.length < 900)
    (k_code : env.codeSize cs (addr tok) = 0 → p ⟨.revert [], st, logs, cs⟩)
    (k_rev : ¬ Answers env cs tok (pullCall tok src dst amt) → ∀ l,
      p ⟨.revert [], st, l, cs ++ [pullCall tok src dst amt]⟩)
    (k_ok : Answers env cs tok (pullCall tok src dst amt) → ∀ mem rd,
      XP P PD call env M ⟨⟨next, rest, mem, st, logs ++ (env.call cs (pullCall tok src dst amt)).logs⟩,
        cs ++ [pullCall tok src dst amt], rd⟩ p) :
    XP P PD call env (M + 100) ⟨⟨0x0596, W tok :: W src.toNat :: W dst.toNat :: W amt :: W ret :: W 1 :: rest,
      mem, st, logs⟩, cs, rd⟩ p := by
  token_call (pullCall tok src dst amt) 0x05c2 0x05c3

set_option maxHeartbeats 0 in
/-- `transfer(dst, amt)` on the token at `tok` and the caller's test of its answer, as `pull_call`. -/
theorem pay_call (next : Nat) {tok amt : Nat} {dst : Addr} (ht : Tested ret next) (hwf : EnvWF env)
    (htok : tok < 2 ^ 160) (hlen : rest.length < 900)
    (k_code : env.codeSize cs (addr tok) = 0 → p ⟨.revert [], st, logs, cs⟩)
    (k_rev : ¬ Answers env cs tok (payCall tok dst amt) → ∀ l,
      p ⟨.revert [], st, l, cs ++ [payCall tok dst amt]⟩)
    (k_ok : Answers env cs tok (payCall tok dst amt) → ∀ mem rd,
      XP P PD call env M ⟨⟨next, rest, mem, st, logs ++ (env.call cs (payCall tok dst amt)).logs⟩,
        cs ++ [payCall tok dst amt], rd⟩ p) :
    XP P PD call env (M + 100) ⟨⟨0x0555, W tok :: W dst.toNat :: W amt :: W ret :: W 1 :: rest,
      mem, st, logs⟩, cs, rd⟩ p := by
  token_call (payCall tok dst amt) 0x0577 0x0578

end BarchanVerify.Proof.PoolOptFns

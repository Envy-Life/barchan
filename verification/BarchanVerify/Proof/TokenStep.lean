import BarchanVerify.Proof.TokenCorrect
import BarchanVerify.Proof.TokenStorage
import BarchanVerify.Proof.Ledger

/-!
# One token call preserves the ledger relation, and so does any sequence (RFC 0008 stage 3)

`token_step` adds to `token_correct` what the transaction does to storage. The post-state still
represents the ledger after the call on `K`, and every slot outside the call's write list is
unchanged. It needs `Distinct`, because two ledger slots that share a word would alias.

`token_conservation` runs any finite sequence of calls under one hash function. Before the
sequence, the balances of `K` sum to the supply word. After it they still sum to that word.
-/

namespace BarchanVerify.Proof.TokenStep

open Evm Spec Spec.Ledger Spec.TokenStorage Proof.Ledger Proof.TokenStorage TokenCorrect

/-! ## Decoded amounts fit in a word -/

theorem arg_lt (cd : List UInt8) (i : Nat) : Spec.Token.arg cd i < wordLimit := by
  unfold Spec.Token.arg wordLimit
  have h := beNat_lt ((cd.drop (4 + 32 * i)).take 32)
  have hl : ((cd.drop (4 + 32 * i)).take 32).length ≤ 32 := List.length_take_le _ _
  have : 256 ^ ((cd.drop (4 + 32 * i)).take 32).length ≤ 2 ^ 256 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 256 > 0) hl) (by decide)
  omega

theorem decode_fits {cd : List UInt8} {m : Method} (h : Spec.Token.decode cd = some m) : fits m := by
  unfold Spec.Token.decode at h
  simp only at h
  repeat' split at h
  all_goals
    cases hA : Spec.Token.addr cd 0 <;> cases hB : Spec.Token.addr cd 1 <;>
      (try simp only [hA, hB, reduceCtorEq, Option.some.injEq, Option.map_some, Option.map_none,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.pure_def] at h) <;>
      (try subst h) <;> first | trivial | exact arg_lt _ _

/-! ## What a call does to the ledger and to storage -/

/-- The ledger after a call with calldata `cd`. A call that does not decode leaves it unchanged. -/
def nextLedger (L : Ledger) (caller value : Nat) (cd : List UInt8) : Ledger :=
  match Spec.Token.decode cd with
  | none => L
  | some m => (Spec.Ledger.step L caller value m).next L

/-- The slots a call may write. -/
def writes (H : List UInt8 → Word) (r : Roots) (caller : Nat) (cd : List UInt8) : List Word :=
  match Spec.Token.decode cd with
  | none => []
  | some m => written H r caller m

/-- Every account a call names is in `K`. -/
def Covered (K : List Nat) (call : Call) : Prop :=
  ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K

theorem tx_post_roots (r : Roots) (call : Call) (σ : Storage) (L : Ledger) (K : List Nat)
    (hD : Distinct call.keccak r K) (hR : R call.keccak r K σ L) (hK : Covered K call) :
    let t := Spec.Token.tx call.keccak r call.address L call.caller.toNat call.value.toNat call.calldata σ
    R call.keccak r K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak r call.caller.toNat call.calldata → t.post σ x = σ x := by
  intro t
  unfold t Spec.Token.tx nextLedger writes
  cases hd : Spec.Token.decode call.calldata with
  | none => exact ⟨hR, fun _ _ => rfl⟩
  | some m =>
    cases hs : Spec.Ledger.step L call.caller.toNat call.value.toNat m with
    | ok ret evs L' =>
      simp only [hs, Tx.post, Result.next]
      exact ⟨commit_R hD hR (hK m hd) (decode_fits hd) hs,
        fun x hx => commit_frame _ _ _ _ _ _ _ hx⟩
    | revert =>
      simp only [hs, Tx.post, Result.next]
      exact ⟨hR, fun _ _ => trivial⟩

theorem tx_post (call : Call) (σ : Storage) (L : Ledger) (K : List Nat)
    (hD : Distinct call.keccak roots K) (hR : R call.keccak roots K σ L) (hK : Covered K call) :
    let t := Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ
    R call.keccak roots K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak roots call.caller.toNat call.calldata → t.post σ x = σ x :=
  tx_post_roots roots call σ L K hD hR hK

/-- **One call.** The runtime performs the specified transaction, its post-state represents the
next ledger on `K`, and it writes only the call's slots. -/
theorem token_step (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hD : Distinct call.keccak roots K) (hR : R call.keccak roots K σ L) (hK : Covered K call) :
    let t := runTx F Runtimes.token call σ
    t = Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ ∧
    R call.keccak roots K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak roots call.caller.toNat call.calldata → t.post σ x = σ x := by
  intro t
  have ht : t = _ := token_correct call σ L K F hF hcd hR hK
  exact ⟨ht, ht ▸ tx_post call σ L K hD hR hK⟩

/-! ## Sequences of calls -/

/-- Run each call in turn on the storage the previous one left. -/
def runCalls (F : Nat) (σ : Storage) : List Call → Storage
  | [] => σ
  | c :: cs => runCalls F ((runTx F Runtimes.token c σ).post σ) cs

/-- The ledger after the same calls. -/
def ledgerAfter (L : Ledger) : List Call → Ledger
  | [] => L
  | c :: cs => ledgerAfter (nextLedger L c.caller.toNat c.value.toNat c.calldata) cs

/-- The conditions each call in a sequence must meet. -/
structure Admitted (H : List UInt8 → Word) (K : List Nat) (call : Call) : Prop where
  keccak : call.keccak = H
  calldata : call.calldata.length < 2 ^ 256
  covered : Covered K call

theorem nextLedger_inv {K : List Nat} {L : Ledger} (h : Inv K L) (call : Call) (hK : Covered K call) :
    Inv K (nextLedger L call.caller.toNat call.value.toNat call.calldata) := by
  unfold nextLedger
  cases hd : Spec.Token.decode call.calldata with
  | none => exact h
  | some m => exact step_inv h _ _ m (hK m hd)

theorem nextLedger_supply (L : Ledger) (c v : Nat) (cd : List UInt8) :
    (nextLedger L c v cd).supply = L.supply := by
  unfold nextLedger
  cases Spec.Token.decode cd with
  | none => rfl
  | some m => exact step_supply L c v m

theorem token_run {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H roots K) (F : Nat)
    (hF : 2000 ≤ F) (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted H K c) :
    ∀ (σ : Storage) (L : Ledger), R H roots K σ L →
      R H roots K (runCalls F σ calls) (ledgerAfter L calls) ∧ (ledgerAfter L calls).supply = L.supply := by
  induction calls with
  | nil => exact fun _ _ hR => ⟨hR, rfl⟩
  | cons c cs ih =>
    intro σ L hR
    have ha := hcalls c (List.mem_cons_self ..)
    have hD' : Distinct c.keccak roots K := ha.keccak ▸ hD
    have hR' : R c.keccak roots K σ L := ha.keccak ▸ hR
    obtain ⟨-, hR2, -⟩ := token_step c σ L K F hF ha.calldata hD' hR' ha.covered
    obtain ⟨h1, h2⟩ := ih (fun c' hc => hcalls c' (List.mem_cons_of_mem _ hc)) _ _ (ha.keccak ▸ hR2)
    exact ⟨h1, h2.trans (nextLedger_supply ..)⟩

theorem ledgerAfter_inv {K : List Nat} {H : List UInt8 → Word} (calls : List Call)
    (hcalls : ∀ c ∈ calls, Admitted H K c) : ∀ L, Inv K L → Inv K (ledgerAfter L calls) := by
  induction calls with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    intro L h
    exact ih (fun c' hc => hcalls c' (List.mem_cons_of_mem _ hc)) _
      (nextLedger_inv h c (hcalls c (List.mem_cons_self ..)).covered)

theorem sumK_congr {K : List Nat} {f g : Nat → Nat} (h : ∀ a ∈ K, f a = g a) : sumK K f = sumK K g := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    simp only [sumK, List.foldr_cons] at *
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **Conservation on the bytes.** Start from storage that represents an invariant ledger on `K`.
After any finite sequence of admitted calls under one hash `H`, the balance slots of `K` sum to
the starting supply word. -/
theorem token_conservation {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H roots K)
    (F : Nat) (hF : 2000 ≤ F) (σ : Storage) (L : Ledger) (hR : R H roots K σ L) (hI : Inv K L)
    (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted H K c) :
    sumK K (fun a => (runCalls F σ calls (balSlot H roots a)).toNat) = (σ roots.supply).toNat := by
  obtain ⟨hR', hs⟩ := token_run hD F hF calls hcalls σ L hR
  have hI' := ledgerAfter_inv calls hcalls L hI
  rw [sumK_congr (fun a ha => hR'.bal a ha), hI'.sum, hs, hR.supply]

end BarchanVerify.Proof.TokenStep

import BarchanVerify.Proof.TokenOptPaths
import BarchanVerify.Proof.TokenStep

/-!
# The optimized `token` runtime meets its specification (RFC 0026)

`tokenOpt_correct`: for every call to the exact `Runtimes.tokenOpt` bytes (1,285 bytes) over
storage `σ` that represents the ledger `L` on `K` at `TokenCorrect.roots = ⟨0, 1, 2⟩`, with every
account the call names in `K`, the transaction the machine performs is `Spec.Token.tx`, for any
hash function, given 2000 steps of fuel and calldata shorter than `2^256` bytes.

Also provides a reusable `token_correct_of_paths` combinator so `TokenAltOptCorrect` shares the
case-dispatch assembly cleanly.
-/

namespace BarchanVerify.Proof.TokenOptCorrect

open Evm Spec Spec.Ledger Spec.TokenStorage Proof.Ledger Proof.TokenStorage Exec TokenOpt
  TokenOptPaths TokenStep
open TokenCorrect (roots arg_eq decode_eq word_eq)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- Reusable path-to-`Spec.Token.tx` assembly for any token runtime `code` at roots `r` whose
dispatch, view, and mutator path lemmas halt within 2000 instructions. -/
theorem token_correct_of_paths (code : List UInt8) (r : Roots)
    (hval_rev : ∀ (call : Call) (σ : Storage), call.value ≠ 0#256 →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (hunk_rev : ∀ (call : Call) (σ : Storage), call.value = 0#256 →
      (beNat (window call.calldata 0) / 2 ^ 224 ≠ 0x18160ddd ∧
       beNat (window call.calldata 0) / 2 ^ 224 ≠ 0x70a08231 ∧
       beNat (window call.calldata 0) / 2 ^ 224 ≠ 0xdd62ed3e ∧
       beNat (window call.calldata 0) / 2 ^ 224 ≠ 0xa9059cbb ∧
       beNat (window call.calldata 0) / 2 ^ 224 ≠ 0x095ea7b3 ∧
       beNat (window call.calldata 0) / 2 ^ 224 ≠ 0x23b872dd) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (hts_ok : ∀ (call : Call) (σ : Storage), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd → call.calldata.length = 4 →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.ret (toBytes (σ r.supply)), σ, []⟩)
    (hts_rev : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd → call.calldata.length ≠ 4 →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (hbal_ok : ∀ (call : Call) (σ : Storage), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x70a08231 → call.calldata.length = 36 →
      beNat (window call.calldata 4) < 2 ^ 160 →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes (σ (balSlot call.keccak r (beNat (window call.calldata 4))))), σ, []⟩)
    (hbal_rev : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x70a08231 →
      (call.calldata.length ≠ 36 ∨ 2 ^ 160 ≤ beNat (window call.calldata 4)) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (hall_ok : ∀ (call : Call) (σ : Storage), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xdd62ed3e → call.calldata.length = 68 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 36) < 2 ^ 160 →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes (σ (allowSlot call.keccak r (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))))), σ, []⟩)
    (hall_rev : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xdd62ed3e →
      (call.calldata.length ≠ 68 ∨ 2 ^ 160 ≤ beNat (window call.calldata 4) ∨
        2 ^ 160 ≤ beNat (window call.calldata 36)) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (htr_rev_args : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb →
      (call.calldata.length ≠ 68 ∨ 2 ^ 160 ≤ beNat (window call.calldata 4) ∨
        beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (htr_self : ∀ (call : Call) (σ : Storage) (bs : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb → call.calldata.length = 68 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 4) ≠ 0 →
      call.caller.toNat ≠ 0 → call.caller.toNat = beNat (window call.calldata 4) →
      σ (balSlot call.keccak r call.caller.toNat) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      beNat (window call.calldata 36) ≤ bs →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes 1#256), σ, [transferLog call call.caller.toNat (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))]⟩)
    (htr_move : ∀ (call : Call) (σ : Storage) (bs bd : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb → call.calldata.length = 68 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 4) ≠ 0 →
      call.caller.toNat ≠ 0 → call.caller.toNat ≠ beNat (window call.calldata 4) →
      σ (balSlot call.keccak r call.caller.toNat) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 4))) = BitVec.ofNat 256 bd → bd < 2 ^ 256 →
      beNat (window call.calldata 36) ≤ bs → bd + beNat (window call.calldata 36) < 2 ^ 256 →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes 1#256),
          (σ.set (balSlot call.keccak r call.caller.toNat)
            (BitVec.ofNat 256 (bs - beNat (window call.calldata 36)))).set
            (balSlot call.keccak r (beNat (window call.calldata 4)))
            (BitVec.ofNat 256 (bd + beNat (window call.calldata 36))),
          [transferLog call call.caller.toNat (beNat (window call.calldata 4))
            (beNat (window call.calldata 36))]⟩)
    (htr_rev_funds : ∀ (call : Call) (σ : Storage) (bs bd : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb → call.calldata.length = 68 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 4) ≠ 0 →
      call.caller.toNat ≠ 0 →
      σ (balSlot call.keccak r call.caller.toNat) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 4))) = BitVec.ofNat 256 bd → bd < 2 ^ 256 →
      (bs < beNat (window call.calldata 36) ∨
        (call.caller.toNat ≠ beNat (window call.calldata 4) ∧
          2 ^ 256 ≤ bd + beNat (window call.calldata 36))) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (happ_ok : ∀ (call : Call) (σ : Storage), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x095ea7b3 → call.calldata.length = 68 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 4) ≠ 0 →
      call.caller.toNat ≠ 0 →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes 1#256),
          σ.set (allowSlot call.keccak r call.caller.toNat (beNat (window call.calldata 4)))
            (BitVec.ofNat 256 (beNat (window call.calldata 36))),
          [approvalLog call call.caller.toNat (beNat (window call.calldata 4))
            (beNat (window call.calldata 36))]⟩)
    (happ_rev : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x095ea7b3 →
      (call.calldata.length ≠ 68 ∨ 2 ^ 160 ≤ beNat (window call.calldata 4) ∨
        beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (htf_rev_args : ∀ (call : Call) (σ : Storage), call.value = 0#256 → call.calldata.length < 2 ^ 256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd →
      (call.calldata.length ≠ 100 ∨ 2 ^ 160 ≤ beNat (window call.calldata 4) ∨
        2 ^ 160 ≤ beNat (window call.calldata 36) ∨
        beNat (window call.calldata 4) = 0 ∨ beNat (window call.calldata 36) = 0) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (htf_self : ∀ (call : Call) (σ : Storage) (al bs : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd → call.calldata.length = 100 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 36) < 2 ^ 160 →
      beNat (window call.calldata 4) ≠ 0 → beNat (window call.calldata 36) ≠ 0 →
      beNat (window call.calldata 4) = beNat (window call.calldata 36) →
      σ (allowSlot call.keccak r (beNat (window call.calldata 4)) call.caller.toNat) = BitVec.ofNat 256 al →
      al < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 4))) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      beNat (window call.calldata 68) ≤ al → beNat (window call.calldata 68) ≤ bs →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes 1#256),
          σ.set (allowSlot call.keccak r (beNat (window call.calldata 4)) call.caller.toNat)
            (BitVec.ofNat 256 (al - beNat (window call.calldata 68))),
          [transferLog call (beNat (window call.calldata 4)) (beNat (window call.calldata 36))
            (beNat (window call.calldata 68))]⟩)
    (htf_move : ∀ (call : Call) (σ : Storage) (al bs bd : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd → call.calldata.length = 100 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 36) < 2 ^ 160 →
      beNat (window call.calldata 4) ≠ 0 → beNat (window call.calldata 36) ≠ 0 →
      beNat (window call.calldata 4) ≠ beNat (window call.calldata 36) →
      σ (allowSlot call.keccak r (beNat (window call.calldata 4)) call.caller.toNat) = BitVec.ofNat 256 al →
      al < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 4))) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 36))) = BitVec.ofNat 256 bd → bd < 2 ^ 256 →
      beNat (window call.calldata 68) ≤ al → beNat (window call.calldata 68) ≤ bs →
      bd + beNat (window call.calldata 68) < 2 ^ 256 →
      Halts code (jumpdests code) call 2000 (State.init σ)
        ⟨.ret (toBytes 1#256),
          ((σ.set (balSlot call.keccak r (beNat (window call.calldata 4)))
              (BitVec.ofNat 256 (bs - beNat (window call.calldata 68)))).set
            (balSlot call.keccak r (beNat (window call.calldata 36)))
              (BitVec.ofNat 256 (bd + beNat (window call.calldata 68)))).set
            (allowSlot call.keccak r (beNat (window call.calldata 4)) call.caller.toNat)
              (BitVec.ofNat 256 (al - beNat (window call.calldata 68))),
          [transferLog call (beNat (window call.calldata 4)) (beNat (window call.calldata 36))
            (beNat (window call.calldata 68))]⟩)
    (htf_rev_funds : ∀ (call : Call) (σ : Storage) (al bs bd : Nat), call.value = 0#256 →
      beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd → call.calldata.length = 100 →
      beNat (window call.calldata 4) < 2 ^ 160 → beNat (window call.calldata 36) < 2 ^ 160 →
      beNat (window call.calldata 4) ≠ 0 → beNat (window call.calldata 36) ≠ 0 →
      σ (allowSlot call.keccak r (beNat (window call.calldata 4)) call.caller.toNat) = BitVec.ofNat 256 al →
      al < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 4))) = BitVec.ofNat 256 bs → bs < 2 ^ 256 →
      σ (balSlot call.keccak r (beNat (window call.calldata 36))) = BitVec.ofNat 256 bd → bd < 2 ^ 256 →
      (al < beNat (window call.calldata 68) ∨ bs < beNat (window call.calldata 68) ∨
        (beNat (window call.calldata 4) ≠ beNat (window call.calldata 36) ∧
          2 ^ 256 ≤ bd + beNat (window call.calldata 68))) →
      Halts code (jumpdests code) call 2000 (State.init σ) ⟨.revert [], σ, []⟩)
    (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hR : R call.keccak r K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F code call σ =
      Spec.Token.tx call.keccak r call.address L call.caller.toNat call.value.toNat call.calldata σ := by
  have hrun : ∀ {f : Frame}, Halts code (jumpdests code) call 2000 (State.init σ) f →
      runTx F code call σ = match f.halt with
        | .ret d => .ok d f.storage f.logs
        | .revert d => .revert d
        | h => .failed h := fun h => by unfold runTx; rw [run_eq h hF]; rfl
  have hbal : ∀ a ∈ K, σ (balSlot call.keccak r a) = BitVec.ofNat 256 (L.bal a) := fun a ha => word_eq _ (hR.bal a ha)
  have hballt : ∀ a ∈ K, L.bal a < 2 ^ 256 := fun a ha => hR.bal a ha ▸ (σ _).isLt
  have hall : ∀ o ∈ K, ∀ s ∈ K, σ (allowSlot call.keccak r o s) = BitVec.ofNat 256 (L.allow o s) :=
    fun o ho s hs => word_eq _ (hR.allow o ho s hs)
  have hallt : ∀ o ∈ K, ∀ s ∈ K, L.allow o s < 2 ^ 256 := fun o ho s hs => hR.allow o ho s hs ▸ (σ _).isLt
  have hsup : σ r.supply = BitVec.ofNat 256 L.supply := word_eq _ hR.supply
  unfold Spec.Token.tx
  by_cases hv : call.value ≠ 0#256
  · rw [hrun (hval_rev call σ hv)]
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simp [h]))
    rcases Spec.Token.decode call.calldata with _ | m
    · rfl
    · simp [Spec.Ledger.step, hv']
  replace hv : call.value = 0#256 := Classical.not_not.mp hv
  have hv' : call.value.toNat = 0 := by simp [hv]
  have w0 := TokenAbi.window_lt call.calldata 4
  have w1 := TokenAbi.window_lt call.calldata 36
  have w2 := TokenAbi.window_lt call.calldata 68
  have hc := call.caller.isLt
  simp only [Spec.Ledger.step, hv', ne_eq, not_true_eq_false, if_false]
  -- totalSupply
  by_cases h1 : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd
  · by_cases hl : call.calldata.length = 4
    · have hd : Spec.Token.decode call.calldata = some .totalSupply := by rw [decode_eq]; simp [h1, hl]
      rw [hd, hrun (hts_ok call σ hv h1 hl)]
      simp [hsup, pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by rw [decode_eq]; simp [h1, hl]
      rw [hd, hrun (hts_rev call σ hv hcd h1 hl)]
  -- balanceOf
  by_cases h2 : beNat (window call.calldata 0) / 2 ^ 224 = 0x70a08231
  · by_cases hok : call.calldata.length = 36 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.balanceOf (beNat (window call.calldata 4))) := by
        rw [decode_eq]
        simp [h2, hok.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega), hok.2]
      have hk := hK _ hd
      rw [hd, hrun (hbal_ok call σ hv h2 hok.1 hok.2)]
      simp [hbal (beNat (window call.calldata 4)) (hk _ (by simp [accounts])), pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 36
        · simp [h2, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]; omega
        · simp [h2, hl]
      rw [hd, hrun (hbal_rev call σ hv hcd h2 (by omega))]
  -- allowance
  by_cases h3 : beNat (window call.calldata 0) / 2 ^ 224 = 0xdd62ed3e
  · by_cases hok : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160 ∧
        beNat (window call.calldata 36) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.allowance (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h3, hok.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hok.2.1, hok.2.2]
      have hk := hK _ hd
      rw [hd, hrun (hall_ok call σ hv h3 hok.1 hok.2.1 hok.2.2)]
      simp [hall (beNat (window call.calldata 4)) (hk _ (by simp [accounts]))
        (beNat (window call.calldata 36)) (hk _ (by simp [accounts])), pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h3, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
            arg_eq call.calldata 36 (by omega)]
          omega
        · simp [h3, hl]
      rw [hd, hrun (hall_rev call σ hv hcd h3 (by omega))]
  -- transfer
  by_cases h4 : beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb
  · by_cases hdec : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.transfer (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h4, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hdec.2]
      have hk := hK _ hd
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0
      · rw [hrun (htr_rev_args call σ hv hcd h4 (by omega))]
        rcases hz with hz | hz <;> simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      have hcK := hk call.caller.toNat (by simp [accounts])
      have haK := hk (beNat (window call.calldata 4)) (by simp [accounts])
      have hs := hbal _ hcK
      have hd' := hbal _ haK
      have hsl := hballt _ hcK
      have hdl := hballt _ haK
      by_cases hf : L.bal call.caller.toNat < beNat (window call.calldata 36) ∨
          (call.caller.toNat ≠ beNat (window call.calldata 4) ∧
            2 ^ 256 ≤ L.bal (beNat (window call.calldata 4)) + beNat (window call.calldata 36))
      · rw [hrun (htr_rev_funds call σ _ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hs hsl hd' hdl hf)]
        simp only [Nat.reducePow] at hf
        rcases hf with hf | ⟨hne, hf⟩ <;>
          by_cases hb : L.bal call.caller.toNat < beNat (window call.calldata 36) <;>
          simp (disch := omega) [hf, if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      by_cases hself : call.caller.toNat = beNat (window call.calldata 4)
      · rw [hrun (htr_self call σ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl (by omega))]
        simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      · rw [hrun (htr_move call σ _ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl hd' hdl
          (by omega) (by omega))]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 4)) + beNat (window call.calldata 36) := by omega
        simp (disch := omega) [hno, if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h4, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]; omega
        · simp [h4, hl]
      rw [hd, hrun (htr_rev_args call σ hv hcd h4 (by omega))]
  -- approve
  by_cases h5 : beNat (window call.calldata 0) / 2 ^ 224 = 0x095ea7b3
  · by_cases hdec : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.approve (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h5, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hdec.2]
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0
      · rw [hrun (happ_rev call σ hv hcd h5 (by omega))]
        rcases hz with hz | hz <;> simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      · rw [hrun (happ_ok call σ hv h5 hdec.1 hdec.2 (by omega) (by omega))]
        simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h5, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]; omega
        · simp [h5, hl]
      rw [hd, hrun (happ_rev call σ hv hcd h5 (by omega))]
  -- transferFrom
  by_cases h6 : beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd
  · by_cases hdec : call.calldata.length = 100 ∧ beNat (window call.calldata 4) < 2 ^ 160 ∧
        beNat (window call.calldata 36) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.transferFrom (beNat (window call.calldata 4))
          (beNat (window call.calldata 36)) (beNat (window call.calldata 68))) := by
        rw [decode_eq]
        simp [h6, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), arg_eq call.calldata 68 (by omega), hdec.2.1, hdec.2.2]
      have hk := hK _ hd
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ beNat (window call.calldata 36) = 0
      · rw [hrun (htf_rev_args call σ hv hcd h6 (by omega))]
        rcases hz with hz | hz <;> simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      have hcK := hk call.caller.toNat (by simp [accounts])
      have haK := hk (beNat (window call.calldata 4)) (by simp [accounts])
      have hbK := hk (beNat (window call.calldata 36)) (by simp [accounts])
      have hal := hall _ haK _ hcK
      have hall' := hallt _ haK _ hcK
      have hs := hbal _ haK
      have hd' := hbal _ hbK
      have hsl := hballt _ haK
      have hdl := hballt _ hbK
      by_cases hf : L.allow (beNat (window call.calldata 4)) call.caller.toNat < beNat (window call.calldata 68) ∨
          L.bal (beNat (window call.calldata 4)) < beNat (window call.calldata 68) ∨
          (beNat (window call.calldata 4) ≠ beNat (window call.calldata 36) ∧
            2 ^ 256 ≤ L.bal (beNat (window call.calldata 36)) + beNat (window call.calldata 68))
      · rw [hrun (htf_rev_funds call σ _ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega)
          hal hall' hs hsl hd' hdl hf)]
        simp only [Nat.reducePow] at hf
        rcases hf with hf | hf | ⟨hne, hf⟩ <;>
          by_cases ha : L.allow (beNat (window call.calldata 4)) call.caller.toNat < beNat (window call.calldata 68) <;>
          by_cases hb : L.bal (beNat (window call.calldata 4)) < beNat (window call.calldata 68) <;>
          simp (disch := omega) [hf, if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      by_cases hself : beNat (window call.calldata 4) = beNat (window call.calldata 36)
      · rw [hrun (htf_self call σ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl (by omega) (by omega))]
        simp (disch := omega) [if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
      · rw [hrun (htf_move call σ _ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl hd' hdl (by omega) (by omega) (by omega))]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 36)) + beNat (window call.calldata 68) := by omega
        simp (disch := omega) [hno, if_pos, if_neg, move, wordLimit, commit, moveWrites, pad, word, Event.toLog]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 100
        · simp [h6, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
            arg_eq call.calldata 36 (by omega)]
          omega
        · simp [h6, hl]
      rw [hd, hrun (htf_rev_args call σ hv hcd h6 (by omega))]
  -- any other selector
  have hd : Spec.Token.decode call.calldata = none := by
    rw [decode_eq]; simp [h1, h2, h3, h4, h5, h6]
  rw [hd, hrun (hunk_rev call σ hv ⟨h1, h2, h3, h4, h5, h6⟩)]

/-- The optimized `token` runtime bytes perform the specified transaction. -/
theorem tokenOpt_correct (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hR : R call.keccak roots K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F Runtimes.tokenOpt call σ =
      Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ :=
  token_correct_of_paths Runtimes.tokenOpt roots
    value_revert unknown_revert totalSupply_ok totalSupply_revert balanceOf_ok balanceOf_revert
    allowance_ok allowance_revert transfer_revert_args transfer_self transfer_move transfer_revert_funds
    approve_ok approve_revert transferFrom_revert_args transferFrom_self transferFrom_move transferFrom_revert_funds
    call σ L K F hF hcd hR hK

/-- **One call.** The optimized `token` runtime performs the specified transaction, preserves `R`,
and writes only the call's slots. -/
theorem tokenOpt_step (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hD : Distinct call.keccak roots K) (hR : R call.keccak roots K σ L) (hK : Covered K call) :
    let t := runTx F Runtimes.tokenOpt call σ
    t = Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ ∧
    R call.keccak roots K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak roots call.caller.toNat call.calldata → t.post σ x = σ x := by
  intro t
  have ht : t = _ := tokenOpt_correct call σ L K F hF hcd hR hK
  exact ⟨ht, ht ▸ tx_post_roots roots call σ L K hD hR hK⟩

end BarchanVerify.Proof.TokenOptCorrect

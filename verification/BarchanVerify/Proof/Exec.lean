import BarchanVerify.Evm

/-!
# Composable execution facts

`Steps n s s'`: from state `s`, the machine takes exactly `n` steps without halting and reaches `s'`,
whatever fuel remains. `Halts n s f`: with at least `n` fuel from `s`, the frame ends as `f`. Both
compose, so a long program is proved block by block and function by function: a lemma about a
basic block or an internal function holds at every call site and is checked once.
-/

namespace BarchanVerify.Proof.Exec

open Evm

variable {code : List UInt8} {dests : List Nat} {call : Call}

def Steps (code : List UInt8) (dests : List Nat) (call : Call) (n : Nat) (s s' : State) : Prop :=
  ∀ fuel, runFrom code dests call (fuel + n) s = runFrom code dests call fuel s'

def Halts (code : List UInt8) (dests : List Nat) (call : Call) (n : Nat) (s : State) (f : Frame) : Prop :=
  ∀ fuel, n ≤ fuel → runFrom code dests call fuel s = f

theorem Steps.refl (s : State) : Steps code dests call 0 s s := fun _ => rfl

theorem Steps.of_eq {s s' : State} (h : s = s') : Steps code dests call 0 s s' := h ▸ Steps.refl s

theorem Steps.cons {n : Nat} {s s₁ s' : State} (h : step code dests call s = .inl s₁)
    (h' : Steps code dests call n s₁ s') : Steps code dests call (n + 1) s s' := by
  intro fuel
  rw [← Nat.add_assoc, runFrom, h]
  exact h' fuel

theorem Steps.trans {n m : Nat} {s₁ s₂ s₃ : State} (h : Steps code dests call n s₁ s₂)
    (h' : Steps code dests call m s₂ s₃) : Steps code dests call (n + m) s₁ s₃ := by
  intro fuel
  rw [show fuel + (n + m) = (fuel + m) + n by omega, h (fuel + m), h' fuel]

theorem Halts.of_step {s : State} {h : Halt} (hs : step code dests call s = .inr h) :
    Halts code dests call 1 s ⟨h, s.storage, s.logs⟩ := by
  intro fuel hf
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [runFrom, hs]

theorem Halts.mono {n m : Nat} {s : State} {f : Frame} (h : Halts code dests call n s f) (hnm : n ≤ m) :
    Halts code dests call m s f := fun fuel hf => h fuel (Nat.le_trans hnm hf)

theorem Steps.halts {n m : Nat} {s s' : State} {f : Frame} (h : Steps code dests call n s s')
    (h' : Halts code dests call m s' f) : Halts code dests call (n + m) s f := by
  intro fuel hf
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + n := ⟨fuel - n, by omega⟩
  rw [h k]
  exact h' k (by omega)

theorem Halts.cons {n : Nat} {s s₁ : State} {f : Frame} (h : step code dests call s = .inl s₁)
    (h' : Halts code dests call n s₁ f) : Halts code dests call (n + 1) s f := by
  intro fuel hf
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [runFrom, h]
  exact h' k (by omega)

theorem Halts.halt {n : Nat} {s : State} {h : Halt} {f : Frame} (hs : step code dests call s = .inr h)
    (hn : 0 < n) (hf : f = ⟨h, s.storage, s.logs⟩) : Halts code dests call n s f :=
  hf ▸ (Halts.of_step hs).mono hn

/-- A halt into a frame given in full: its halt is what `step` returns, its storage and logs the
state's. -/
theorem Halts.halt_eq {n : Nat} {s : State} {f : Frame} (hs : step code dests call s = .inr f.halt)
    (hst : f.storage = s.storage) (hlg : f.logs = s.logs) (hn : 0 < n) : Halts code dests call n s f := by
  obtain ⟨h, σ, l⟩ := f
  simp only at hs hst hlg
  subst hst hlg
  exact Halts.halt hs hn rfl

theorem Halts.of_eq_state {n m : Nat} {s s' : State} {f : Frame} (h : Halts code dests call m s f)
    (hs : s = s') (hm : m ≤ n) : Halts code dests call n s' f :=
  hs ▸ h.mono hm

/-- Lets `simp` fold a branch between two successor states into one successor state, which `split`
then cases on. -/
theorem ite_inl {α β : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Sum.inl a : α ⊕ β) else Sum.inl b) = Sum.inl (if c then a else b) := by
  split <;> rfl

/-- A whole run from the initial state. -/
theorem run_eq {n fuel : Nat} {σ : Storage} {f : Frame} (h : Halts code (jumpdests code) call n (State.init σ) f)
    (hf : n ≤ fuel) : run fuel code call σ = f := h fuel hf

end BarchanVerify.Proof.Exec

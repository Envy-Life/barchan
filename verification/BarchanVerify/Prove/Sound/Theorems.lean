import BarchanVerify.Prove.Sound.Run
import BarchanVerify.Prove.Sound.Spec
import BarchanVerify.Prove.Sound.Agree

/-!
# Accepted certificates verify a contract (RFC 0033)

`Verified.of_checks` turns the kernel's checks of one build into the contract's theorem. `Verified.history` extends
that theorem from one transaction to every finite history after creation.
-/

namespace BarchanVerify.Prove

open Evm Proof.Exec

variable {E : Env} {m : Model}

/-! ## The separation assumption -/

theorem word_mod (r : Nat) : toW (Int.ofNat (r % 2 ^ 256)) = word (r : Nat) := by
  apply BitVec.eq_of_toNat_eq
  simp [toW, word, BitVec.toNat_ofInt]
  omega

theorem rootSlots_eq : (m.roots.map fun r => Int.ofNat (r % 2 ^ 256)).map toW = m.rootSlots := by
  simp only [List.map_map, Model.rootSlots]
  exact List.map_congr_left fun r _ => word_mod r

theorem names_roots : m.names.roots.map toW = m.rootSlots := rootSlots_eq
theorem initNames_roots : m.initNames.roots.map toW = m.rootSlots := rootSlots_eq

theorem roots_range : ∀ r ∈ m.roots.map (fun r => Int.ofNat (r % 2 ^ 256)), 0 ≤ r ∧ r < W := by
  intro r h
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
  have : n % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  exact ⟨Int.natCast_nonneg _, by unfold W; exact Int.ofNat_lt.mpr this⟩

theorem addr_word (a : Addr) : toW (a.toNat : Int) = a.setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp [toW, BitVec.toNat_setWidth]

theorem callKeys_eq : m.names.keys.map (·.word E) = m.callKeys E.call E.σ := by
  simp only [Model.names, Model.callKeys, List.map_cons, List.map_append, List.map_map, T.word, T.den_atom, List.cons_append]
  congr 1
  · exact addr_word _
  congr 1
  · exact addr_word _
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, T.den_atom, T.den, Env.op, toW_ofW]
    rfl
  · refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp, T.den_atom, T.den, Env.op, toW_ofW, rootT, natT]
    rw [word_mod]

theorem initKeys_eq : m.initNames.keys.map (·.word E) = m.initKeys E.call E.args := by
  simp only [Model.initNames, Model.initKeys, List.map_cons, List.map_map, T.word, T.den_atom]
  congr 1
  · exact addr_word _
  congr 1
  · exact addr_word _
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, T.den_atom, T.den, Env.op, toW_ofW]
    rfl

theorem atom_word (hE : E.Valid) {k : Nat} (hk : k ≤ 9) (a b : T) : (T.atom (.op k a b)).IsWord E := by
  simp only [T.IsWord, T.den_atom, T.den]
  exact Env.op_word hE hk _ _

theorem Model.names_sound (hE : E.Valid) (h : m.Separated E.call.keccak (m.callKeys E.call E.σ)) : m.names.Sound E where
  separate := by rw [callKeys_eq, names_roots]; exact h.1
  keys := by
    intro k hk
    simp only [Model.names, List.mem_cons, List.mem_append, List.mem_map] at hk
    rcases hk with (rfl | rfl | ⟨i, _, rfl⟩) | ⟨r, _, rfl⟩ <;> exact atom_word hE (by decide) _ _
  roots := roots_range
  fresh := by simp [Model.names]

theorem Model.initNames_sound (hE : E.Valid) (h : m.Separated E.call.keccak (m.initKeys E.call E.args))
    (hσ : E.σ = fun _ => 0) : m.initNames.Sound E where
  separate := by rw [initKeys_eq, initNames_roots]; exact h.1
  keys := by
    intro k hk
    simp only [Model.initNames, List.mem_cons, List.mem_map] at hk
    rcases hk with rfl | rfl | ⟨i, _, rfl⟩ <;> exact atom_word hE (by decide) _ _
  roots := roots_range
  fresh := fun _ => hσ

theorem sums_mem {i : Inv} {n : Int} {r : Nat} (hi : i ∈ m.invariants) (h : (n, Total.sum r) ∈ i.terms) : r ∈ m.sums := by
  simp only [Model.sums, List.mem_flatMap, List.mem_filterMap]
  exact ⟨i, hi, _, h, rfl⟩

/-! ## One transaction -/

theorem Ends.runTx {code : List UInt8} {n fuel : Nat} {s : Effects} {e : Ending}
    (h : Ends E code n (State.init E.σ) s e) (hf : n ≤ fuel) : Evm.runTx fuel code E.call E.σ = e.tx E code s := by
  obtain ⟨f, hh, he, hr⟩ := h
  have hrun : Evm.run fuel code E.call E.σ = f := hh fuel hf
  cases e with
  | ret d =>
    obtain ⟨h1, h2, _⟩ := hr d rfl
    simp only [Evm.runTx, hrun, he, Ending.halt, Ending.tx, h1, h2]
  | revert d => simp only [Evm.runTx, hrun, he, Ending.halt, Ending.tx]

theorem Ends.writes {code : List UInt8} {n : Nat} {st : State} {s : Effects} {e : Ending} (h : Ends E code n st s e) :
    ∀ d, e = .ret d → WritesOk E s.writes := fun d hd =>
  let ⟨_, _, _, hr⟩ := h
  (hr d hd).2.2

/-- One call: what an accepted check of its case says. -/
theorem provesCall_sound {P : Code} {code : List UInt8} {long depth fuel : Nat} {Γ : Ctx} {c : Cert SState}
    (hE : E.Valid) (hS : m.Separated E.call.keccak (m.callKeys E.call E.σ)) (hP : CodeRel E P code long) (h : Ctx.holds E Γ)
    (hk : m.provesCall P Γ depth fuel c = true) {enough : Nat} (hf : steps long fuel depth ≤ enough) :
    runTx enough code E.call E.σ = m.call E.call E.σ ∧
      ∀ i ∈ m.invariants, i.value E.call.keccak ((m.call E.call E.σ).post E.σ) = i.value E.call.keccak E.σ := by
  have hO := Cert.ops_sound SState hE
  have hN := Model.names_sound hE hS
  obtain ⟨Γ₁, s, e, c₁, h₁, hends, hstop⟩ := runDepth_sound hE hN hP (fun _ => rfl) h hk
  simp only [finishRun] at hstop
  obtain ⟨Γ₂, o, ms, c₂, h₂, hw, hcall, hagree⟩ := symCall_sound hO hE hN m code h₁ hstop
  obtain ⟨htx, hinv⟩ := agree_sound (code := code) hO hE hN (fun i hi n r hr => by
    have := hS.2 r (sums_mem hi hr)
    rwa [callKeys_eq, names_roots]) h₂ hends.writes hw hagree
  rw [hcall]
  exact ⟨(hends.runTx hf).trans htx, hinv⟩

/-- One creation. `off` is where the installed code starts in the known code. -/
theorem provesCreate_sound {P : Code} {known runtime : List UInt8} {long depth fuel off : Nat} {Γ : Ctx} {c : Cert SState}
    (hE : E.Valid) (hS : m.Separated E.call.keccak (m.initKeys E.call E.args)) (hσ : E.σ = fun _ => 0)
    (hP : CodeRel E P (known ++ E.args) long) (hoff : (known.drop off).take runtime.length = runtime)
    (h : Ctx.holds E Γ) (hk : m.provesCreate P off runtime.length Γ depth fuel c = true)
    {enough : Nat} (hf : steps long fuel depth ≤ enough) :
    runTx enough (known ++ E.args) E.call E.σ = m.create runtime E.call E.args ∧
      ∀ i ∈ m.invariants, i.value E.call.keccak ((m.create runtime E.call E.args).post E.σ) = i.value E.call.keccak E.σ := by
  have hO := Cert.ops_sound SState hE
  have hN := Model.initNames_sound hE hS hσ
  obtain ⟨Γ₁, s, e, c₁, h₁, hends, hstop⟩ := runDepth_sound hE hN hP (fun _ => rfl) h hk
  simp only [finishRun] at hstop
  obtain ⟨Γ₂, o, ms, c₂, h₂, hw, hcall, hagree⟩ := symCreate_sound hO hE hN hσ m (known ++ E.args) runtime h₁ hstop
  obtain ⟨htx, hinv⟩ := agree_sound (code := known ++ E.args) hO hE hN (fun i hi n r hr => by
    have := hS.2 r (sums_mem hi hr)
    rwa [initKeys_eq, initNames_roots]) h₂ hends.writes hw hagree
  have hcode : piecesOf E (known ++ E.args) [.code off runtime.length] = runtime := by
    simp only [piecesOf, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Piece.bytes]
    apply List.ext_getElem
    · simp
    intro i hi hi'
    have hk : known[off + i]? = some runtime[i] := by
      rw [← List.getElem?_eq_getElem hi', ← List.getElem?_drop, ← List.getElem?_take_of_lt hi', hoff]
    have hl : off + i < known.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.getElem_map, List.getElem_range, byteAt, List.getD, List.getElem?_append_left hl, hk]
    rfl
  rw [hcall]
  refine ⟨(hends.runTx hf).trans (htx.trans ?_), ?_⟩
  · simp only [hcode]
  · intro i hi
    rw [← hinv i hi]
    cases o <;> rfl

/-! ## The contract's theorem -/

theorem sumTo_zero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih]

theorem Inv.value_zero (H : List UInt8 → Word) (i : Inv) : i.value H (fun _ => 0) = 0 := by
  unfold Inv.value
  induction i.terms with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c, t⟩ := t
    have ht : t.value H (fun _ => 0) = 0 := by
      cases t
      · rfl
      · exact sumTo_zero _
    simp only [List.foldr_cons, ih, ht]
    simp

/-- The checks of one build: its code, every case of a call and every case of creation. -/
theorem Verified.of_checks {R C : Code} {tR tC : Proof.DecodeTree.InstrTree} {creation runtime : List UInt8}
    {long off n depth fuel : Nat} {calls inits : Split}
    (hR : R.ok runtime tR long = true) (hC : C.ok creation tC long = true)
    (sizes : runtime.length = n ∧ n < 2 ^ 256 ∧ R.creation = false ∧ C.creation = true)
    (hoff : (creation.drop off).take n = runtime)
    (hcalls : ∀ Γ ∈ calls.parts [], ∃ c, m.provesCall R Γ depth fuel c = true)
    (hinits : ∀ Γ ∈ inits.parts [], ∃ c, m.provesCreate C off n Γ depth fuel c = true) :
    Verified m creation runtime := by
  obtain ⟨rfl, hRl, hRc, hCc⟩ := sizes
  have onCall : ∀ (call : Call) (σ : Storage), m.Admits call σ → ∀ fuel' ≥ steps long fuel depth,
      runTx fuel' runtime call σ = m.call call σ ∧
        ∀ i ∈ m.invariants, i.value call.keccak ((m.call call σ).post σ) = i.value call.keccak σ := by
    intro call σ h fuel' hf
    let E : Env := ⟨call, σ, []⟩
    have hE : E.Valid := ⟨h.1, by simp [E]⟩
    obtain ⟨Γ, hΓ, hold⟩ := calls.covers (E := E) Ctx.holds_nil
    obtain ⟨c, hc⟩ := hcalls Γ hΓ
    exact provesCall_sound hE h.2 (Code.ok_runtime hR hRc hRl) hold hc hf
  have onCreate : ∀ (call : Call) (args : List UInt8), creation.length + args.length < 2 ^ 256 →
      m.Separated call.keccak (m.initKeys call args) → ∀ fuel' ≥ steps long fuel depth,
      Evm.create fuel' (creation ++ args) call (fun _ => 0) = m.create runtime call args ∧
        ∀ i ∈ m.invariants, i.value call.keccak ((m.create runtime call args).post fun _ => 0) = 0 := by
    intro call args hl h fuel' hf
    let E : Env := ⟨{ call with calldata := [] }, fun _ => 0, args⟩
    have hE : E.Valid := ⟨by simp [E], by simp only [E]; omega⟩
    obtain ⟨Γ, hΓ, hold⟩ := inits.covers (E := E) Ctx.holds_nil
    obtain ⟨c, hc⟩ := hinits Γ hΓ
    have := provesCreate_sound hE h rfl
      (Code.ok_creation hC hCc rfl (by simp only [E, List.length_append]; exact hl)) hoff hold hc hf
    simp only [E, Model.create_calldata, Inv.value_zero] at this
    exact this
  exact {
    create := ⟨_, fun f hf call args hl h => (onCreate call args hl h f hf).1⟩
    call := ⟨_, fun f hf call σ h => (onCall call σ h f hf).1⟩
    initial := fun call args hl h code σ logs hok i hi => by
      have := (onCreate call args hl h _ (Nat.le_refl _)).2 i hi
      rwa [hok] at this
    kept := fun call σ h i hi hold => by
      have := (onCall call σ h _ (Nat.le_refl _)).2 i hi
      exact this.trans hold }

/-! ## Every finite history -/

theorem Model.run_history {creation runtime : List UInt8} (h : Verified m creation runtime) :
    ∃ enough, ∀ fuel ≥ enough, ∀ (H : List UInt8 → Word) (calls : List Call) (σ : Storage), m.AdmitsAll H calls σ →
      history (fun c σ => runTx fuel runtime c σ) calls σ = history m.call calls σ := by
  obtain ⟨enough, hcall⟩ := h.call
  refine ⟨enough, fun fuel hf H calls => ?_⟩
  induction calls with
  | nil => intro σ _; rfl
  | cons c cs ih =>
    intro σ ⟨_, ha, hs⟩
    simp only [history, hcall fuel hf c σ ha, ih _ hs]

theorem Model.history_invariant {creation runtime : List UInt8} (h : Verified m creation runtime)
    (H : List UInt8 → Word) {i : Inv} (hi : i ∈ m.invariants) :
    ∀ (calls : List Call) (σ : Storage), m.AdmitsAll H calls σ → i.holds H σ → i.holds H (history m.call calls σ).2
  | [], _, _, h0 => h0
  | c :: cs, σ, ⟨hH, ha, hs⟩, h0 => by
    subst hH
    exact Model.history_invariant h _ hi cs _ hs (h.kept c σ ha i hi h0)

/-- From creation through any finite list of calls, the bytecode's outcomes and storage are the specification's, and
every invariant holds after each of them. -/
theorem Verified.history {creation runtime : List UInt8} (h : Verified m creation runtime) :
    ∃ enough, ∀ fuel ≥ enough, ∀ (call : Call) (args : List UInt8), creation.length + args.length < 2 ^ 256 →
      m.Separated call.keccak (m.initKeys call args) →
      ∀ code σ logs, Evm.create fuel (creation ++ args) call (fun _ => 0) = .ok code σ logs →
        m.create runtime call args = .ok code σ logs ∧
        ∀ calls, m.AdmitsAll call.keccak calls σ →
          Prove.history (fun c σ => runTx fuel runtime c σ) calls σ = Prove.history m.call calls σ ∧
          ∀ i ∈ m.invariants, i.holds call.keccak (Prove.history m.call calls σ).2 := by
  obtain ⟨n₁, h₁⟩ := h.create
  obtain ⟨n₂, h₂⟩ := Model.run_history h
  refine ⟨max n₁ n₂, fun fuel hf call args hl hs code σ logs hok => ?_⟩
  have hc := h₁ fuel (by omega) call args hl hs
  rw [hok] at hc
  refine ⟨hc.symm, fun calls ha => ⟨h₂ fuel (by omega) _ calls σ ha, fun i hi => ?_⟩⟩
  exact Model.history_invariant h _ hi calls σ ha (h.initial call args hl hs code σ logs hc.symm i hi)

end BarchanVerify.Prove

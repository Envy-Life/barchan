import BarchanVerify.Prove.Machine
import BarchanVerify.Prove.Model

/-!
# The specification on terms, and the comparison with a finished frame (RFC 0033)

When the symbolic machine ends a path, the specification runs on the same terms under the same path
condition. Every choice it makes must follow from that condition or split it. Then the two outcomes, every
storage word and every log must agree, and each invariant's change must be zero.
-/

namespace BarchanVerify.Prove

open Evm

structure MSym where
  locals : List T
  effects : Effects
  deriving Repr, Inhabited

inductive SOutcome where
  | ret (ws : List T)
  | revert
  | panic (code : Nat)
  deriving Repr, Inhabited

section
variable {C R : Type} (O : Ops C R) (N : Names)

def getT : List T → Nat → T
  | [], _ => .num 0
  | t :: _, 0 => t
  | _ :: l, i + 1 => getT l i

def natT (n : Nat) : T := .num (.ofNat n)

/-- The slot of a field, as a word. -/
def rootT (r : Nat) : T := natT (r % 2 ^ 256)

/-- Evaluates an expression to the term of its integer. -/
def Ex.sym (s : MSym) : Ex → Ctx → C → (Ctx → T → C → R) → R
  | num n, Γ, c, k => k Γ (.num n) c
  | var i, Γ, c, k => k Γ (getT s.locals i) c
  | caller, Γ, c, k => k Γ (.atom .caller) c
  | self, Γ, c, k => k Γ (.atom .self) c
  | get r, Γ, c, k => readSlot O N (rootT r) s.effects.writes Γ c k
  | get1 r a, Γ, c, k => a.sym s Γ c fun Γ a c => readSlot O N (.atom (.kec a (rootT r))) s.effects.writes Γ c k
  | get2 r a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c =>
      readSlot O N (.atom (.kec b (.atom (.kec a (rootT r))))) s.effects.writes Γ c k
  | add a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.add a b) c
  | sub a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.sub a b) c
  | mul a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.mkMul a b) c
  | div a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.mkDiv a b) c
  | mod a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.mkMod a b) c
  | lt a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.mkLt a b) c
  | eq a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c => k Γ (T.mkEq a b) c
  | not a, Γ, c, k => a.sym s Γ c fun Γ a c => k Γ (T.mkIsz a) c
  | and a b, Γ, c, k => a.sym s Γ c fun Γ a c => truth O 16 Γ a c fun Γ v c =>
      bif v then b.sym s Γ c fun Γ b c => k Γ (T.toBool b) c else k Γ (.num 0) c
  | or a b, Γ, c, k => a.sym s Γ c fun Γ a c => truth O 16 Γ a c fun Γ v c =>
      bif v then k Γ (.num 1) c else b.sym s Γ c fun Γ b c => k Γ (T.toBool b) c
  | ite q a b, Γ, c, k => q.sym s Γ c fun Γ q c => truth O 16 Γ q c fun Γ v c =>
      bif v then a.sym s Γ c k else b.sym s Γ c k
  | band a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c =>
      isW Γ a c fun Γ c => isW Γ b c fun Γ c => opAnd O Γ a b c k
  | bor a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c =>
      isW Γ a c fun Γ c => isW Γ b c fun Γ c => opOr O Γ a b c k
  | bxor a b, Γ, c, k => a.sym s Γ c fun Γ a c => b.sym s Γ c fun Γ b c =>
      isW Γ a c fun Γ c => isW Γ b c fun Γ c => k Γ (T.mkXor a b) c
where
  /-- Continues only if the term is a word. -/
  isW (Γ : Ctx) (t : T) (c : C) (k : Ctx → C → R) : R :=
    bif t.fits then k Γ c else
      O.must (.notWord t) Γ (.ge t) c fun Γ c =>
        O.must (.notWord t) Γ (.ge (T.sub (.num (W - 1)) t)) c k

def Ex.symList (s : MSym) : List Ex → Ctx → C → (Ctx → List T → C → R) → R
  | [], Γ, c, k => k Γ [] c
  | e :: es, Γ, c, k => e.sym O N s Γ c fun Γ t c => Ex.sym.isW O Γ t c fun Γ c =>
      Ex.symList s es Γ c fun Γ ts c => k Γ (t :: ts) c

inductive SFlow where
  | next (s : MSym)
  | stopped (s : MSym)
  | done (o : SOutcome) (s : MSym)

def symIterate (f : Nat → MSym → Ctx → C → (Ctx → SFlow → C → R) → R) :
    Nat → Nat → MSym → Ctx → C → (Ctx → SFlow → C → R) → R
  | 0, _, s, Γ, c, k => k Γ (.next s) c
  | n + 1, i, s, Γ, c, k => f i s Γ c fun Γ o c => match o with
    | .next s => symIterate f n (i + 1) s Γ c k
    | .stopped s => k Γ (.next s) c
    | o => k Γ o c

def MSym.put (s : MSym) (slot v : T) (Γ : Ctx) (c : C) (k : Ctx → SFlow → C → R) : R :=
  Ex.sym.isW O Γ v c fun Γ c => k Γ (.next { s with effects := { s.effects with writes := (slot, v) :: s.effects.writes } }) c

def St.sym : St → MSym → Ctx → C → (Ctx → SFlow → C → R) → R
  | skip, s, Γ, c, k => k Γ (.next s) c
  | seq a b, s, Γ, c, k => a.sym s Γ c fun Γ o c => match o with
    | .next s => b.sym s Γ c k
    | o => k Γ o c
  | set i e, s, Γ, c, k => e.sym O N s Γ c fun Γ t c => k Γ (.next { s with locals := s.locals.set i t }) c
  | put r e, s, Γ, c, k => e.sym O N s Γ c fun Γ t c => s.put O (rootT r) t Γ c k
  | put1 r a e, s, Γ, c, k => a.sym O N s Γ c fun Γ a c => e.sym O N s Γ c fun Γ t c =>
      s.put O (.atom (.kec a (rootT r))) t Γ c k
  | put2 r a b e, s, Γ, c, k => a.sym O N s Γ c fun Γ a c => b.sym O N s Γ c fun Γ b c => e.sym O N s Γ c fun Γ t c =>
      s.put O (.atom (.kec b (.atom (.kec a (rootT r))))) t Γ c k
  | require q, s, Γ, c, k => q.sym O N s Γ c fun Γ q c => truth O 16 Γ q c fun Γ v c =>
      bif v then k Γ (.next s) c else k Γ (.done .revert s) c
  | check code q, s, Γ, c, k => q.sym O N s Γ c fun Γ q c => truth O 16 Γ q c fun Γ v c =>
      bif v then k Γ (.next s) c else k Γ (.done (.panic code) s) c
  | emit ts ds, s, Γ, c, k => Ex.symList O N s ts Γ c fun Γ ts c => Ex.symList O N s ds Γ c fun Γ ds c =>
      k Γ (.next { s with effects := { s.effects with logs := ⟨ts, ds.map .word⟩ :: s.effects.logs } }) c
  | ite q a b, s, Γ, c, k => q.sym O N s Γ c fun Γ q c => truth O 16 Γ q c fun Γ v c =>
      bif v then a.sym s Γ c k else b.sym s Γ c k
  | loop i n body, s, Γ, c, k =>
      symIterate (fun j s => body.sym { s with locals := s.locals.set i (natT j) }) n 0 s Γ c k
  | stop, s, Γ, c, k => k Γ (.stopped s) c
  | ret es, s, Γ, c, k => Ex.symList O N s es Γ c fun Γ ts c => k Γ (.done (.ret ts) s) c

/-! ## Parameters and dispatch -/

/-- Whether a word is canonical, as a condition term. -/
def Ty.symCanonical (t : T) : Ty → T
  | uint b => T.mkLt t (.num (2 ^ b))
  | int b => T.toBool (T.add (T.mkLt t (.num (2 ^ (b - 1)))) (T.sub (.num 1) (T.mkLt t (.num (W - 2 ^ (b - 1))))))
  | address => T.mkLt t (.num A)
  | bool => T.mkLt t (.num 2)
  | bytes k => T.mkIsz (T.mkModN t (2 ^ (256 - 8 * k)))
  | enum k => T.mkLt t (natT k)

def symParams : List (T × Ty) → Ctx → C → (Ctx → Bool → C → R) → R
  | [], Γ, c, k => k Γ true c
  | (t, ty) :: ps, Γ, c, k => truth O 16 Γ (ty.symCanonical t) c fun Γ v c =>
      bif v then symParams ps Γ c k else k Γ false c

def Entry.sym (e : Entry) (args : List T) (Γ : Ctx) (c : C) (k : Ctx → SOutcome → MSym → C → R) : R :=
  symParams O (args.zip e.params) Γ c fun Γ v c =>
    let s : MSym := ⟨args ++ List.replicate (e.locals - e.params.length) (.num 0), ⟨[], []⟩⟩
    bif v then
      e.body.sym O N s Γ c fun Γ o c => match o with
        | .next s => k Γ (.ret []) s c
        | .stopped s => k Γ (.ret []) s c
        | .done o s => k Γ o s c
    else k Γ .revert s c

def symFind : List Entry → Ctx → C → (Ctx → Option Entry → C → R) → R
  | [], Γ, c, k => k Γ none c
  | e :: es, Γ, c, k => truth O 16 Γ (T.mkEq selT (natT e.selector)) c fun Γ v c =>
      bif v then k Γ (some e) c else symFind es Γ c k

def noEffects : MSym := ⟨[], ⟨[], []⟩⟩

def Model.symCall (m : Model) (Γ : Ctx) (c : C) (k : Ctx → SOutcome → MSym → C → R) : R :=
  truth O 16 Γ (.atom .value) c fun Γ v c =>
    bif v then k Γ .revert noEffects c else
      symFind O m.entries Γ c fun Γ e c => match e with
        | none => k Γ .revert noEffects c
        | some e => truth O 16 Γ (T.mkLt (.atom .cdsize) (natT (4 + 32 * e.params.length))) c fun Γ short c =>
            bif short then k Γ .revert noEffects c else
              e.sym O N ((List.range e.params.length).map fun i => .atom (.cd (4 + 32 * i))) Γ c k

def Model.symCreate (m : Model) (Γ : Ctx) (c : C) (k : Ctx → SOutcome → MSym → C → R) : R :=
  truth O 16 Γ (.atom .value) c fun Γ v c =>
    bif v then k Γ .revert noEffects c else
      truth O 16 Γ (T.mkLt (.atom .argsize) (natT (32 * m.init.params.length))) c fun Γ short c =>
        bif short then k Γ .revert noEffects c else
          m.init.sym O N ((List.range m.init.params.length).map fun i => .atom (.arg i)) Γ c k

/-! ## Comparing outcomes -/

def eqT (w : Why) (a b : T) (Γ : Ctx) (c : C) (k : Ctx → C → R) : R :=
  bif T.same a b then k Γ c else evalBits O 16 Γ (T.sub a b) c fun Γ d c => O.must w Γ (.eq d) c k

def eqWords (w : Why) : List T → List T → Ctx → C → (Ctx → C → R) → R
  | [], [], Γ, c, k => k Γ c
  | a :: l, b :: r, Γ, c, k => eqT O w a b Γ c fun Γ c => eqWords w l r Γ c k
  | _, _, Γ, c, _ => O.fail w Γ c

def eqPieces (w : Why) : List Piece → List Piece → Ctx → C → (Ctx → C → R) → R
  | [], [], Γ, c, k => k Γ c
  | .word a :: l, .word b :: r, Γ, c, k => eqT O w a b Γ c fun Γ c => eqPieces w l r Γ c k
  | .byte a :: l, .byte b :: r, Γ, c, k => bif Nat.beq a b then eqPieces w l r Γ c k else O.fail w Γ c
  | _, _, Γ, c, _ => O.fail w Γ c

def eqLogs (w : Why) : List SLog → List SLog → Ctx → C → (Ctx → C → R) → R
  | [], [], Γ, c, k => k Γ c
  | a :: l, b :: r, Γ, c, k => eqWords O w a.topics b.topics Γ c fun Γ c =>
      eqPieces O w a.data b.data Γ c fun Γ c => eqLogs w l r Γ c k
  | _, _, Γ, c, _ => O.fail w Γ c

/-- Each listed slot reads the same after both lists of writes. -/
def eqSlots (w : Why) (l r : List (T × T)) : List (T × T) → Ctx → C → (Ctx → C → R) → R
  | [], Γ, c, k => k Γ c
  | (s, _) :: ws, Γ, c, k => readSlot O N s l Γ c fun Γ a c => readSlot O N s r Γ c fun Γ b c =>
      eqT O w a b Γ c fun Γ c => eqSlots w l r ws Γ c k

def sameSlots : List (T × T) → List (T × T) → Bool
  | [], [] => true
  | a :: l, b :: r => T.same a.1 b.1 && sameSlots l r
  | _, _ => false

def eqWrites (w : Why) (l r : List (T × T)) (Γ : Ctx) (c : C) (k : Ctx → C → R) : R :=
  bif sameSlots l r then eqWords O w (l.map (·.2)) (r.map (·.2)) Γ c k
  else eqSlots O N w l r (l ++ r) Γ c k

def eqEffects (a b : Effects) (Γ : Ctx) (c : C) (k : Ctx → C → R) : R :=
  eqWrites O N (.differs "storage") a.writes b.writes Γ c fun Γ c => eqLogs O (.differs "logs") a.logs b.logs Γ c k

/-- The change that some writes make to a total. A write outside the total's mapping leaves it alone, which is
where the separation of mappings is used. -/
def Total.delta (t : Total) : List (T × T) → Ctx → C → (Ctx → T → C → R) → R
  | [], Γ, c, k => k Γ (.num 0) c
  | (s, v) :: w, Γ, c, k => Total.delta t w Γ c fun Γ d c =>
      let step := fun Γ c => readSlot O N s w Γ c fun Γ old c => k Γ (T.add (T.sub v old) d) c
      let bad := fun c => O.fail (.invariant "a write to a slot the invariant cannot place") Γ c
      match s, t with
      | .num a, .field r => bif iEq a (.ofNat (r % 2 ^ 256)) then step Γ c else k Γ d c
      | .num a, .sum _ => bif hasI a N.roots then k Γ d c else bad c
      | _, _ => match N.entry s with
        | some (x, p) => match p, t with
          | .num q, .sum r => bif iEq q (.ofNat (r % 2 ^ 256)) then
              O.must (.invariant "an entry under a key that is not an address") Γ (.ge (T.sub (.num (A - 1)) x)) c step
            else k Γ d c
          | _, _ => k Γ d c
        | none => bad c

def sumDelta (writes : List (T × T)) : List (Int × Total) → Ctx → C → (Ctx → T → C → R) → R
  | [], Γ, c, k => k Γ (.num 0) c
  | (n, t) :: ts, Γ, c, k =>
      bif hasI (.ofNat (t.root % 2 ^ 256)) N.roots then
        t.delta O N writes Γ c fun Γ d c => sumDelta writes ts Γ c fun Γ e c => k Γ (T.axpy n d e) c
      else O.fail (.badSpec "an invariant over an undeclared field") Γ c

def keepAll (writes : List (T × T)) : List Inv → Ctx → C → (Ctx → C → R) → R
  | [], Γ, c, k => k Γ c
  | i :: is, Γ, c, k => sumDelta O N writes i.terms Γ c fun Γ d c =>
      eqT O (.invariant i.name) d (.num 0) Γ c fun Γ c => keepAll writes is Γ c k

/-- Compares a finished frame with the specification's outcome. `runtime` is the piece a constructor returns. -/
def agree (invs : List Inv) (runtime : Option (List Piece)) (e : Ending) (s : Effects) (o : SOutcome) (m : MSym)
    (Γ : Ctx) (c : C) (k : Ctx → C → R) : R :=
  match e, o with
  | .ret d, .ret ws =>
    let same := fun Γ c => eqEffects O N s m.effects Γ c fun Γ c => keepAll O N m.effects.writes invs Γ c k
    match runtime with
    | some p => bif sameList Piece.same d p then same Γ c else O.fail (.differs "the installed code") Γ c
    | none => eqPieces O (.differs "the returned data") d (ws.map .word) Γ c same
  | .revert d, .revert => match d with
    | [] => k Γ c
    | _ => O.fail (.differs "the revert data") Γ c
  | .revert d, .panic code =>
    eqPieces O (.differs "the revert data") d [.byte 0x4e, .byte 0x48, .byte 0x7b, .byte 0x71, .word (natT code)] Γ c k
  | .ret _, _ => O.fail (.differs "the code returns where the specification reverts") Γ c
  | .revert _, _ => O.fail (.differs "the code reverts where the specification returns") Γ c

end

/-- The words the separation assumption names in a call: the caller, the contract, each possible argument word,
and each field without keys. -/
def Model.names (m : Model) : Names where
  keys := .atom .caller :: .atom .self ::
    ((List.range m.width).map fun i => T.atom (.cd (4 + 32 * i))) ++
    (m.scalars.map fun r => T.atom (.sload (rootT r)))
  roots := m.roots.map fun r => .ofNat (r % 2 ^ 256)
  fresh := false

def Model.initNames (m : Model) : Names where
  keys := .atom .caller :: .atom .self :: ((List.range m.init.params.length).map fun i => T.atom (.arg i))
  roots := m.roots.map fun r => .ofNat (r % 2 ^ 256)
  fresh := true

section
variable {C R : Type} (O : Ops C R) (M : Joins C R) (finish : Ctx → C → R)

/-- Where a frame or a region ends. -/
def finishRun (N : Names) (spec : Ctx → C → (Ctx → SOutcome → MSym → C → R) → R) (invs : List Inv)
    (runtime : Option (List Piece)) (J : Option (Join SState)) (Γ : Ctx) (s : Effects) (e : Ending) (c : C) : R :=
  match J with
  | some j => M.leave j Γ s e c
  | none => spec Γ c fun Γ o m c => agree O N invs runtime e s o m Γ c finish

/-- Every path of the runtime from the facts `Γ` does what the specification says. -/
def checkCall (m : Model) (P : Code) (Γ : Ctx) (depth fuel : Nat) (c : C) : R :=
  runDepth O m.names P M fuel (finishRun O M finish m.names (m.symCall O m.names) m.invariants none) depth none
    0 Γ [] [] ⟨[], []⟩ c

/-- Every path of the creation code does what the specification says, and returns the code from `at`. -/
def checkCreate (m : Model) (P : Code) (off len : Nat) (Γ : Ctx) (depth fuel : Nat) (c : C) : R :=
  runDepth O m.initNames P M fuel
    (finishRun O M finish m.initNames (m.symCreate O m.initNames) m.invariants (some [.code off len])) depth none
    0 Γ [] [] ⟨[], []⟩ c

end

/-- A case distinction. Its parts are checked apart, which bounds the time and memory of each check. -/
inductive Split where
  | part
  | on (l : Lit) (yes no : Split)
  deriving Repr, Inhabited

/-- What is known in each part. -/
def Split.parts : Split → Ctx → List Ctx
  | part, Γ => [Γ]
  | on l y n, Γ => y.parts (l :: Γ) ++ n.parts (l.not :: Γ)

/-- The kernel's checks. -/
def Model.provesCall (m : Model) (P : Code) (Γ : Ctx) (depth fuel : Nat) (c : Cert SState) : Bool :=
  checkCall (Cert.ops SState) Cert.joins (fun _ c => match c with | .done => true | _ => false) m P Γ depth fuel c

def Model.provesCreate (m : Model) (P : Code) (off len : Nat) (Γ : Ctx) (depth fuel : Nat) (c : Cert SState) : Bool :=
  checkCreate (Cert.ops SState) Cert.joins (fun _ c => match c with | .done => true | _ => false) m P off len Γ depth fuel c

end BarchanVerify.Prove

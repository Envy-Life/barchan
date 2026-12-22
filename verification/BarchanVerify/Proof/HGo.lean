import Lean
import BarchanVerify.Proof.HStep
import BarchanVerify.Proof.Word
import BarchanVerify.Proof.TokenAbi
import BarchanVerify.Proof.DecodeTree

/-!
# Running a path of a single-frame contract by unification

`hgoCore` mirrors `XGo.xgoCore` for `Exec.Halts`: it reads instructions from `<ns>.instrTree`
(`decode_at`) and jump destinations from `<ns>.dest_at`, steps each instruction by unification
using `Proof/HStep.lean`, and normalises only at `JUMPI` branch conditions (dropping infeasible
branches with `omega`), helper calls and halts.
-/

namespace BarchanVerify.Proof.HGo

open Evm Exec HStep Word

/-- Discharges side conditions: stack depth, and bounds and comparisons of the numbers in words. -/
macro "hdisch" : tactic =>
  `(tactic| first | assumption | decide | ((try simp only [List.length_cons, List.length_nil]); omega))

macro "hlen" : tactic => `(tactic| (simp only [List.length_cons, List.length_nil]; omega))

/-- Words as numbers: normalise operations on `BitVec.ofNat 256 n` words and scratch memory reads. -/
syntax "hnorm" (" [" term,* "]")? (" at " ident)? : tactic

macro_rules
  | `(tactic| hnorm $[[$ts,*]]? $[at $h]?) => do
    let extra ← ((ts.map (·.getElems)).getD #[]).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    match h with
    | some h => `(tactic| simp (disch := hdisch) [BitVec.toNat_ofNat, BarchanVerify.Proof.Word.toNat_zero_word, Nat.reduceMod, Nat.reducePow,
      Nat.mod_eq_of_lt, W_lt, W_eq, W_eq_zero, W_sub_eq_zero, W_sub, W_add, W_add_wrap, W_not, W_addmod,
      W_lo, W_lo', W_lo64, W_lo64', W_shr, W_shl, W_or_limbs, W_or_limbs', TokenAbi.calldataload_W, TokenAbi.setWidth_W,
      TokenAbi.read_pair, TokenAbi.read_word, TokenAbi.ofBytes_toBytes, TokenAbi.ofBytes_read_word, TokenAbi.mstore_codecopy_zero,
      TokenAbi.read_codecopy_zero, TokenAbi.read_none, -BitVec.ofNat_toNat, $extra,*] at $h:ident)
    | none => `(tactic| simp (disch := hdisch) [BitVec.toNat_ofNat, BarchanVerify.Proof.Word.toNat_zero_word, Nat.reduceMod, Nat.reducePow,
      Nat.mod_eq_of_lt, W_lt, W_eq, W_eq_zero, W_sub_eq_zero, W_sub, W_add, W_add_wrap, W_not, W_addmod,
      W_lo, W_lo', W_lo64, W_lo64', W_shr, W_shl, W_or_limbs, W_or_limbs', TokenAbi.calldataload_W, TokenAbi.setWidth_W,
      TokenAbi.read_pair, TokenAbi.read_word, TokenAbi.ofBytes_toBytes, TokenAbi.ofBytes_read_word, TokenAbi.mstore_codecopy_zero,
      TokenAbi.read_codecopy_zero, TokenAbi.read_none, -BitVec.ofNat_toNat, $extra,*])

open Lean Meta Elab Tactic

/-- The program counter and stack of a `Halts` goal whose state is written out. -/
def goalState? (g : MVarId) : MetaM (Option (Nat × Expr)) := do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless t.isAppOfArity ``Halts 6 do return none
  let s := t.getAppArgs[4]!
  unless s.isAppOfArity ``Evm.State.mk 5 do return none
  match (s.getAppArgs[0]!).nat? with
  | some pc => return some (pc, s.getAppArgs[1]!)
  | none => return none

/-- The literal `t` of a stack whose top is `BitVec.ofNat 256 t`. -/
def topLiteral? (st : Expr) : Option Nat := do
  guard (st.isAppOfArity ``List.cons 3)
  let w := st.getAppArgs[1]!
  guard (w.isAppOfArity ``BitVec.ofNat 2)
  (w.getAppArgs[1]!).nat?

/-- Run `tac` on `g`; the goals it leaves, or `none` (state restored) if it fails. -/
def tryOn (g : MVarId) (tac : TSyntax `tactic) : TacticM (Option (List MVarId)) := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic tac
    return some (← getGoals)
  catch _ =>
    saved.restore
    return none

/-- Extracts every `(pc, instrExpr)` entry from a `DecodeTree.InstrTree` definition expression
without kernel reduction. -/
partial def collectInstrTree (e : Expr) (acc : Std.HashMap Nat Expr) : Std.HashMap Nat Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``DecodeTree.InstrTree.node 4 then
    let args := e.getAppArgs
    let acc := match args[0]!.nat? with
      | some pc => acc.insert pc args[1]!
      | none => acc
    let acc := collectInstrTree args[2]! acc
    collectInstrTree args[3]! acc
  else
    acc

/-- Loads `<ns>.instrTree` from the environment into a `HashMap` keyed by PC. -/
def loadInstrMap (env : Environment) (ns : Name) : Std.HashMap Nat Expr :=
  match env.find? (ns ++ `instrTree) with
  | some (.defnInfo info) => collectInstrTree info.value {}
  | _ => {}

/-- One instruction at `pc` with instruction `i` (from `<ns>.instrTree`). The goals that follow,
or `none` if the goal is left to the proof (e.g., at `RETURN` or `REVERT` or an unknown opcode). -/
def stepOnce (ns : Name) (extra : Array Term) (g : MVarId) (pc : Nat) (st : Expr) (i : Expr) :
    TacticM (Option (List MVarId)) := do
  let next (n : Nat) : TSyntax `term := Syntax.mkNumLit (toString (pc + 1 + n))
  let p1 := next 0
  let pcLit : TSyntax `term := Syntax.mkNumLit (toString pc)
  let decodeAt := mkIdent (ns ++ `decode_at)
  let destAt := mkIdent (ns ++ `dest_at)
  let fact ← `(term| ($decodeAt (pc := $pcLit) rfl))
  let ctor := i.getAppFn.constName!
  let simple (lemma : Name) : TacticM (Option (List MVarId)) := do
    tryOn g (← `(tactic| refine $(mkIdent lemma) $fact (pc' := $p1) rfl ?_))
  let pushing (lemma : Name) : TacticM (Option (List MVarId)) := do
    tryOn g (← `(tactic| refine $(mkIdent lemma) $fact (pc' := $p1) rfl (by hlen) ?_))
  match ctor with
  | ``Instr.push =>
    let some w := (i.getAppArgs[0]!).nat? | return none
    tryOn g (← `(tactic| refine HStep.h_push $fact (pc' := $(next w)) rfl (by hlen) ?_))
  | ``Instr.dup =>
    let some n := (i.getAppArgs[0]!).nat? | return none
    pushing (Name.mkStr `BarchanVerify.Proof.HStep s!"h_dup{n}")
  | ``Instr.swap =>
    let some n := (i.getAppArgs[0]!).nat? | return none
    simple (Name.mkStr `BarchanVerify.Proof.HStep s!"h_swap{n}")
  | ``Instr.log =>
    if (i.getAppArgs[0]!).nat? == some 3 then
      match ← simple ``HStep.h_log3_word with
      | some gs => return some gs
      | none => simple ``HStep.h_log3
    else return none
  | ``Instr.address => pushing ``HStep.h_address
  | ``Instr.caller => pushing ``HStep.h_caller
  | ``Instr.callvalue => pushing ``HStep.h_callvalue
  | ``Instr.calldatasize => pushing ``HStep.h_calldatasize
  | ``Instr.codesize => pushing ``HStep.h_codesize
  | ``Instr.codecopy => simple ``HStep.h_codecopy
  | ``Instr.keccak256 =>
    match ← simple ``HStep.h_keccak256_pair with
    | some gs => return some gs
    | none => simple ``HStep.h_keccak256
  | ``Instr.jump =>
    match topLiteral? st with
    | some t =>
      let tLit : TSyntax `term := Syntax.mkNumLit (toString t)
      tryOn g (← `(tactic| refine HStep.h_jump $fact ($destAt (pc := $tLit) rfl) (by decide) ?_))
    | none => tryOn g (← `(tactic| refine HStep.h_jump_word $fact (by assumption) ?_))
  | ``Instr.jumpi =>
    let some t := topLiteral? st | return none
    let tLit : TSyntax `term := Syntax.mkNumLit (toString t)
    let some gs ← tryOn g (← `(tactic| refine HStep.h_jumpi $fact (pc' := $p1) rfl ($destAt (pc := $tLit) rfl) (by decide) ?_ ?_))
      | return none
    let mut out := []
    for b in gs do
      let some bs ← tryOn b (← `(tactic| intro hc)) | out := out ++ [b]; continue
      let mut left := bs
      for b' in bs do
        if let some r ← tryOn b' (← `(tactic| hnorm [$extra,*] at hc)) then left := r
      match left with
      | [b''] =>
        if (← tryOn b'' (← `(tactic| (exfalso; first | omega | (with_reducible contradiction))))).isSome then continue
        out := out ++ [b'']
      | _ => out := out ++ left
    return some out
  | ``Instr.revert => return none
  | ``Instr.return_ => return none
  | ``Instr.add => simple ``HStep.h_add
  | ``Instr.mul => simple ``HStep.h_mul
  | ``Instr.sub => simple ``HStep.h_sub
  | ``Instr.addmod => simple ``HStep.h_addmod
  | ``Instr.lt => simple ``HStep.h_lt
  | ``Instr.gt => simple ``HStep.h_gt
  | ``Instr.eq => simple ``HStep.h_eq
  | ``Instr.and => simple ``HStep.h_and
  | ``Instr.or => simple ``HStep.h_or
  | ``Instr.not_ => simple ``HStep.h_not
  | ``Instr.shl => simple ``HStep.h_shl
  | ``Instr.shr => simple ``HStep.h_shr
  | ``Instr.iszero => simple ``HStep.h_iszero
  | ``Instr.calldataload => simple ``HStep.h_calldataload
  | ``Instr.pop => simple ``HStep.h_pop
  | ``Instr.mload => simple ``HStep.h_mload
  | ``Instr.sload => simple ``HStep.h_sload
  | ``Instr.sstore => simple ``HStep.h_sstore
  | ``Instr.mstore =>
    match ← simple ``HStep.h_mstore_zero with
    | some gs => return some gs
    | none =>
      match topLiteral? st with
      | some _ => tryOn g (← `(tactic| refine HStep.h_mstore_lit $fact (pc' := $p1) rfl (by decide) ?_))
      | none => simple ``HStep.h_mstore
  | ``Instr.jumpdest => simple ``HStep.h_jumpdest
  | _ => return none

/-- Step every `Halts` goal until it stops at `stops`, a `RETURN`/`REVERT`, or a non-literal jump,
using a pre-loaded instruction map. -/
def hgoCoreWithMap (ns : Name) (instrMap : Std.HashMap Nat Expr) (stops : List Nat)
    (extra : Array Term := #[]) : TacticM Unit := do
  let start ← getGoals
  let mut work := start
  let mut stuck : List MVarId := []
  while true do
    match work with
    | [] => break
    | g :: rest =>
      work := rest
      let some (pc, st) ← g.withContext (goalState? g) | stuck := stuck ++ [g]; continue
      if !start.contains g && stops.contains pc then
        stuck := stuck ++ [g]
        continue
      let some i := instrMap[pc]? | stuck := stuck ++ [g]; continue
      match ← g.withContext (stepOnce ns extra g pc st i) with
      | some gs => work := gs ++ work
      | none => stuck := stuck ++ [g]
  setGoals stuck

/-- Step every `Halts` goal until it stops at `stops`, a `RETURN`/`REVERT`, or a non-literal jump. -/
def hgoCore (ns : Name) (stops : List Nat) (extra : Array Term := #[]) : TacticM Unit := do
  let env ← getEnv
  hgoCoreWithMap ns (loadInstrMap env ns) stops extra

/-- Closes a `RETURN` or `REVERT` goal at `pc` using `HStep.h_return` / `HStep.h_revert` from
`<ns>.decode_at` and a pre-loaded instruction map. -/
def closeHaltAtWithMap (ns : Name) (instrMap : Std.HashMap Nat Expr) (extra : Array Term)
    (g : MVarId) : TacticM Bool := do
  let some (pc, _) ← g.withContext (goalState? g) | return false
  let some i := instrMap[pc]? | return false
  let pcLit : TSyntax `term := Syntax.mkNumLit (toString pc)
  let decodeAt := mkIdent (ns ++ `decode_at)
  let fact ← `(term| ($decodeAt (pc := $pcLit) rfl))
  let ctor := i.getAppFn.constName!
  let lemma? := match ctor with
    | ``Instr.revert => some ``HStep.h_revert
    | ``Instr.return_ => some ``HStep.h_return
    | _ => none
  let some lemma := lemma? | return false
  let some _ ← g.withContext (tryOn g (← `(tactic|
    ((first
      | refine HStep.h_revert_empty $fact (by omega) ?_
      | refine HStep.h_return_word $fact (by omega) ?_
      | refine $(mkIdent lemma) $fact (by omega) ?_)
     try hnorm [$extra,*]
     try simp only [Frame.mk.injEq, Evm.Halt.revert.injEq, Evm.Halt.ret.injEq,
       List.nil_append, List.cons.injEq, Log.mk.injEq, and_true, true_and]
     try and_intros
     all_goals first
       | (with_reducible rfl)
       | (apply congrArg (BitVec.ofNat 256); omega))))) | return false
  return (← getGoals).isEmpty

/-- Closes a `RETURN` or `REVERT` goal at `pc` using `HStep.h_return` / `HStep.h_revert` from `<ns>.decode_at`. -/
def closeHaltAt (ns : Name) (extra : Array Term) (g : MVarId) : TacticM Bool := do
  let env ← getEnv
  closeHaltAtWithMap ns (loadInstrMap env ns) extra g

theorem set_congr {σ σ' : Storage} {k k' v v' : Word} (hσ : σ = σ') (hk : k = k') (hv : v = v') :
    σ.set k v = σ'.set k' v' := by
  rw [hσ, hk, hv]

macro "hstorage" : tactic =>
  `(tactic| (
    (try dsimp only)
    all_goals repeat' (first | (with_reducible rfl) | apply set_congr | (apply congrArg (BitVec.ofNat 256); omega))
    done))

/-- Closes a token halt goal using a pre-loaded instruction map and topic `CODECOPY` lemma. -/
def tryCloseTokenWithMap (decodeNs : Name) (instrMap : Std.HashMap Nat Expr)
    (topicLemma : Name) (extra : Array Term) (g : MVarId) : TacticM Bool := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| first | (exfalso; omega) | (with_reducible rfl)))
    if (← getGoals).isEmpty then return true
  catch _ =>
    saved.restore
  if ← closeHaltAtWithMap decodeNs instrMap extra g then
    return true
  setGoals [g]
  let saved2 ← saveState
  let some (pc, _) ← g.withContext (goalState? g) | saved2.restore; return false
  let some i := instrMap[pc]? | saved2.restore; return false
  let pcLit : TSyntax `term := Syntax.mkNumLit (toString pc)
  let decodeAt := mkIdent (decodeNs ++ `decode_at)
  let fact ← `(term| ($decodeAt (pc := $pcLit) rfl))
  let lemma? := match i.getAppFn.constName! with
    | ``Instr.revert => some ``HStep.h_revert
    | ``Instr.return_ => some ``HStep.h_return
    | _ => none
  let some lemma := lemma? | saved2.restore; return false
  try
    withoutRecover <| evalTactic (← `(tactic| (
      (first
        | refine HStep.h_revert_empty $fact (by omega) ?_
        | refine HStep.h_return_word $fact (by omega) ?_
        | refine $(mkIdent lemma) $fact (by omega) ?_)
      try hnorm [$(mkIdent topicLemma), $extra,*]
      try simp only [Frame.mk.injEq, Evm.Halt.revert.injEq, Evm.Halt.ret.injEq,
        List.nil_append, List.cons.injEq, Log.mk.injEq, and_true, true_and]
      try and_intros
      all_goals first
        | (with_reducible rfl)
        | hstorage
        | rfl
        | (apply congrArg Evm.toBytes; apply congrArg (BitVec.ofNat 256); omega)
        | (apply congrArg (BitVec.ofNat 256); omega))))
    if (← getGoals).isEmpty then return true
    saved2.restore
    return false
  catch _ =>
    saved2.restore
    return false

/-- Applies the token `spend_call` or `move_call` helper and discharges side goals with a pre-loaded
instruction map. -/
def callTokenHelperWithMap (decodeNs : Name) (instrMap : Std.HashMap Nat Expr)
    (topicLemma spendCall moveCall : Name) (extra : Array Term) (g : MVarId) :
    TacticM (Option (List MVarId)) := do
  let destAt := mkIdent (decodeNs ++ `dest_at)
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| try hnorm [$extra,*]))
    withoutRecover <| evalTactic (← `(tactic|
      first
      | refine $(mkIdent spendCall) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      | refine $(mkIdent moveCall) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  catch _ =>
    saved.restore
    return none
  let mut next : List MVarId := []
  for side in (← getGoals) do
    setGoals [side]
    let s ← saveState
    let closed ← try
        withoutRecover <| evalTactic (← `(tactic| first
          | omega
          | (simp only [List.length_cons, List.length_nil]; omega)
          | (simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; exact $destAt rfl)))
        pure (← getGoals).isEmpty
      catch _ => do
        s.restore
        pure false
    unless closed do
      evalTactic (← `(tactic| intros))
      evalTactic (← `(tactic| try simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))
      for k in (← getGoals) do
        unless ← tryCloseTokenWithMap decodeNs instrMap topicLemma extra k do next := next ++ [k]
  return some next

/-- Shared token `hgo` driver: loads `<decodeNs>.instrTree` once per invocation and steps, closes
halts, and dispatches `spend_call`/`move_call` across all branch leaves. -/
def runTokenHgo (decodeNs : Name) (stops : List Nat) (topicLemma spendCall moveCall : Name)
    (extra : Array Term) : TacticM Unit := do
  let env ← getEnv
  let instrMap := loadInstrMap env decodeNs
  let mut work := (← getGoals)
  let mut stuck : List MVarId := []
  while true do
    match work with
    | [] => break
    | g :: rest =>
      work := rest
      setGoals [g]
      hgoCoreWithMap decodeNs instrMap stops extra
      for h in (← getGoals) do
        if ← tryCloseTokenWithMap decodeNs instrMap topicLemma extra h then continue
        match ← callTokenHelperWithMap decodeNs instrMap topicLemma spendCall moveCall extra h with
        | some next => work := work ++ next
        | none => stuck := stuck ++ [h]
  setGoals stuck

end BarchanVerify.Proof.HGo

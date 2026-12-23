import BarchanVerify.Prove.ModelSym
import Lean

/-!
# Certificates in generated files (RFC 0033)

A certificate repeats the same terms many times. A generated file stores it as a list of distinct expression
nodes, and `dag%` rebuilds the expression with that sharing. For certificates neither side is trusted: the kernel
type-checks the rebuilt expression and evaluates the check on it. The specification's `Model` and the bytes in the
theorem's statement are written the same way, and there the round trip is trusted.
-/

namespace BarchanVerify.Prove.Dag

open Lean Elab Term

/-- Numerals without the `OfNat` wrapper, which the kernel would unfold each time. -/
scoped instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
scoped instance (priority := high) : ToExpr Int where
  toExpr
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  toTypeExpr := mkConst ``Int

scoped instance (priority := high) {n : Nat} : ToExpr (BitVec n) where
  toExpr b := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit n) (mkRawNatLit b.toNat)
  toTypeExpr := mkApp (mkConst ``BitVec) (mkRawNatLit n)

deriving instance ToExpr for T
deriving instance ToExpr for Lit
deriving instance ToExpr for Split
deriving instance ToExpr for Item
deriving instance ToExpr for Just
deriving instance ToExpr for LitJ
deriving instance ToExpr for Fact
deriving instance ToExpr for Cell
deriving instance ToExpr for Piece
deriving instance ToExpr for SLog
deriving instance ToExpr for Effects
deriving instance ToExpr for SState
deriving instance ToExpr for Join
deriving instance ToExpr for Cert
deriving instance ToExpr for Evm.Instr
deriving instance ToExpr for Block
deriving instance ToExpr for BlockTree
deriving instance ToExpr for Proof.DecodeTree.DestTree
deriving instance ToExpr for Proof.DecodeTree.InstrTree
deriving instance ToExpr for Code
deriving instance ToExpr for Ty
deriving instance ToExpr for Ex
deriving instance ToExpr for St
deriving instance ToExpr for Entry
deriving instance ToExpr for Total
deriving instance ToExpr for Inv
deriving instance ToExpr for Model

structure Out where
  seen : Std.HashMap Expr Nat := {}
  text : String := ""

/-- Appends `e`'s new nodes. `c` is a constant and how many
universes it takes, all zero; `n` is a numeral, `s` a name and `a` an application of two
earlier nodes. -/
partial def put (e : Expr) : StateM Out Nat := do
  if let some i := (← get).seen[e]? then return i
  let line ← match e with
    | .const n ls => pure s!"c{n},{ls.length}"
    | .lit (.strVal s) => pure s!"s{s}"
    | .lit (.natVal n) => pure s!"n{n}"
    | .app f a => do
      let i ← put f
      let j ← put a
      pure s!"a{i},{j}"
    | _ => pure "?"
  modifyGet fun s => (s.seen.size, { seen := s.seen.insert e s.seen.size, text := s.text ++ line ++ " " })

def encode (e : Expr) : String := ((put e).run {}).2.text

def decode (s : String) : Except String Expr := do
  let mut out : Array Expr := #[]
  for w in s.splitOn " " do
    if w.isEmpty then continue
    let r := (w.drop 1).toString
    match w.front with
    | 'c' =>
      match r.splitOn "," with
      | [n, k] => out := out.push (.const n.toName (List.replicate (k.toNat?.getD 0) Level.zero))
      | _ => throw s!"not a constant: {w}"
    | 's' => out := out.push (mkStrLit r)
    | 'n' => match r.toNat? with
      | some n => out := out.push (mkRawNatLit n)
      | none => throw s!"not a numeral: {w}"
    | 'a' => match r.splitOn "," with
      | [i, j] => match i.toNat?.bind (out[·]?), j.toNat?.bind (out[·]?) with
        | some f, some a => out := out.push (.app f a)
        | _, _ => throw s!"not an earlier node: {w}"
      | _ => throw s!"not an application: {w}"
    | _ => throw s!"unknown node: {w}"
  match out.back? with
  | some e => return e
  | none => throw "an empty graph"

/-- The expression that the string describes. -/
elab "dag% " s:str : term => do
  match decode s.getString with
  | .ok e => return e
  | .error m => throwError m

end BarchanVerify.Prove.Dag

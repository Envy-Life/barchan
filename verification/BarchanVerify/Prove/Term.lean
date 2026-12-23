import BarchanVerify.Evm

/-!
# Symbolic words as integer terms (RFC 0033)

A `T` denotes an integer. The symbolic machine keeps one for every word it holds, with the invariant that the
integer is the word's unsigned value, so comparisons need no reasoning about wrapping. A linear value is a
sorted sum `c₁·a₁ + … + n` whose summands are atoms: calldata words, storage reads, hashes, products,
quotients, remainders and the truth values of comparisons. Every operation keeps that shape, so two
computations of one value usually become the same term.

The functions here run in the Lean kernel. They use `Nat` literals and Boolean tests only.
-/

namespace BarchanVerify.Prove

open Evm

/-! ## Integer tests that reduce in the kernel -/

def iEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def iLe : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc a, .negSucc b => Nat.ble b a
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false

def iMin (a b : Int) : Int := bif iLe a b then a else b
def iMax (a b : Int) : Int := bif iLe a b then b else a

/-- `2²⁵⁶`, the number of words. -/
def W : Int := 0x10000000000000000000000000000000000000000000000000000000000000000

/-- `2¹⁶⁰`, the number of addresses. -/
def A : Int := 0x10000000000000000000000000000000000000000

/-! ## Terms -/

/-- A term. The kernel instantiates one branch per constructor at every step of a recursion, so there are only
three, and an operator is a number. -/
inductive T where
  | num (n : Int)
  /-- `c·a + r` for an atom `a`. -/
  | lin (c : Int) (a r : T)
  /-- An atom: operator `k` applied to two terms. `T.cd` and the names after it list the operators. -/
  | op (k : Nat) (a b : T)
  deriving Repr, Inhabited, DecidableEq

namespace T

/-- The calldata word at a fixed offset. -/
@[match_pattern] abbrev cd (off : Nat) : T := .op 0 (.num (.ofNat off)) (.num 0)
@[match_pattern] abbrev cdsize : T := .op 1 (.num 0) (.num 0)
@[match_pattern] abbrev caller : T := .op 2 (.num 0) (.num 0)
@[match_pattern] abbrev self : T := .op 3 (.num 0) (.num 0)
@[match_pattern] abbrev origin : T := .op 4 (.num 0) (.num 0)
@[match_pattern] abbrev value : T := .op 5 (.num 0) (.num 0)
/-- Word `i` of the constructor arguments, and their length in bytes. -/
@[match_pattern] abbrev arg (i : Nat) : T := .op 6 (.num (.ofNat i)) (.num 0)
@[match_pattern] abbrev argsize : T := .op 7 (.num 0) (.num 0)
/-- A read of the storage the call started with. -/
@[match_pattern] abbrev sload (k : T) : T := .op 8 k (.num 0)
/-- `keccak256` of two words. -/
@[match_pattern] abbrev kec (a b : T) : T := .op 9 a b
@[match_pattern] abbrev mul (a b : T) : T := .op 10 a b
/-- Integer quotient and remainder, rounded so that the remainder of a positive divisor is not negative. -/
@[match_pattern] abbrev div (a b : T) : T := .op 11 a b
@[match_pattern] abbrev mod (a b : T) : T := .op 12 a b
/-- One if the term is negative, else zero. -/
@[match_pattern] abbrev neg (a : T) : T := .op 13 a (.num 0)
/-- One if the term is zero, else zero. -/
@[match_pattern] abbrev isz (a : T) : T := .op 14 a (.num 0)
@[match_pattern] abbrev band (a b : T) : T := .op 15 a b
@[match_pattern] abbrev bor (a b : T) : T := .op 16 a b
@[match_pattern] abbrev bxor (a b : T) : T := .op 17 a b

end T

/-- What a term's atoms read: the call, the storage it starts from, and a constructor's arguments. -/
structure Env where
  call : Call
  σ : Storage
  args : List UInt8

/-- The integer a word stands for. -/
def ofW (w : Word) : Int := Int.ofNat w.toNat

/-- The word an integer stands for, modulo `2²⁵⁶`. -/
def toW (n : Int) : Word := BitVec.ofInt 256 n

/-- The hash of two words. -/
def hash2 (H : List UInt8 → Word) (a b : Word) : Word := H (toBytes a ++ toBytes b)

/-- What operator `k` gives for two integers. -/
def Env.op (E : Env) (k : Nat) (x y : Int) : Int :=
  match k with
  | 0 => ofW (calldataload E.call.calldata x.toNat)
  | 1 => E.call.calldata.length
  | 2 => E.call.caller.toNat
  | 3 => E.call.address.toNat
  | 4 => E.call.origin.toNat
  | 5 => ofW E.call.value
  | 6 => ofW (calldataload E.args (32 * x.toNat))
  | 7 => E.args.length
  | 8 => ofW (E.σ (toW x))
  | 9 => ofW (hash2 E.call.keccak (toW x) (toW y))
  | 10 => x * y
  | 11 => x / y
  | 12 => x % y
  | 13 => if x < 0 then 1 else 0
  | 14 => if x = 0 then 1 else 0
  | 15 => ofW (toW x &&& toW y)
  | 16 => ofW (toW x ||| toW y)
  | 17 => ofW (toW x ^^^ toW y)
  | _ => 0

def T.den (E : Env) : T → Int
  | num n => n
  | lin c a r => c * a.den E + r.den E
  | op k a b => E.op k (a.den E) (b.den E)

/-! ## A total order, so that equal sums have equal terms -/

def intCmp (a b : Int) : Ordering :=
  bif iEq a b then .eq else bif iLe a b then .lt else .gt

/-- `.eq` only for equal terms. -/
def T.cmp : T → T → Ordering
  | num a, y => match y with
    | num b => intCmp a b
    | _ => .lt
  | lin c a r, y => match y with
    | num _ => .gt
    | lin d b s => match T.cmp a b with
      | .eq => match T.cmp r s with
        | .eq => intCmp c d
        | o => o
      | o => o
    | op .. => .lt
  | op k a b, y => match y with
    | op l c d => bif Nat.beq k l then (match T.cmp a c with
        | .eq => T.cmp b d
        | o => o)
      else bif Nat.ble k l then .lt else .gt
    | _ => .gt

def T.same (a b : T) : Bool := match T.cmp a b with | .eq => true | _ => false

/-! ## Linear arithmetic -/

/-- An atom as a linear value. -/
def T.atom (a : T) : T := .lin 1 a (.num 0)

/-- `c·a + t` for an atom `a`. -/
def T.addAtom (c : Int) (a : T) : T → T
  | num n => bif iEq c 0 then .num n else .lin c a (.num n)
  | lin d b r =>
    match T.cmp a b with
    | .lt => bif iEq c 0 then .lin d b r else .lin c a (.lin d b r)
    | .eq => bif iEq (c + d) 0 then r else .lin (c + d) b r
    | .gt => .lin d b (T.addAtom c a r)
  | t => .lin c a (.lin 1 t (.num 0))

def T.addNum (n : Int) : T → T
  | num m => .num (n + m)
  | lin d b r => .lin d b (T.addNum n r)
  | t => .lin 1 t (.num n)

/-- `k·s + t` -/
def T.axpy (k : Int) : T → T → T
  | num n, t => T.addNum (k * n) t
  | lin c a r, t => T.addAtom (k * c) a (T.axpy k r t)
  | a, t => T.addAtom k a t

def T.add (a b : T) : T := T.axpy 1 a b
def T.sub (a b : T) : T := T.axpy (-1) b a
def T.scale (k : Int) (a : T) : T := bif iEq k 0 then .num 0 else T.axpy k a (.num 0)

/-! ## Bounds -/

/-- Bounds of `[a, b]·[c, d]`. -/
def mulRng (x y : Int × Int) : Int × Int :=
  let p := x.1 * y.1; let q := x.1 * y.2; let r := x.2 * y.1; let s := x.2 * y.2
  (iMin (iMin p q) (iMin r s), iMax (iMax p q) (iMax r s))

def divRng (b : T) (x y : Int × Int) : Int × Int :=
  match b with
  | .num m => bif iLe 1 m then (x.1 / m, x.2 / m) else (iMin x.1 (-x.2), iMax x.2 (-x.1))
  | _ => bif iLe 0 x.1 && iLe 0 y.1 then (0, x.2) else (iMin (iMin x.1 (-x.2)) (-1), iMax (iMax x.2 (-x.1)) 1)

def modRng (x y : Int × Int) : Int × Int :=
  bif iLe 1 y.1 then (0, bif iLe 0 x.1 then iMin x.2 (y.2 - 1) else y.2 - 1)
  else (iMin 0 x.1, iMax (iMax x.2 (y.2 - 1)) (-y.1 - 1))

/-- Bounds of operators 15 to 17 and of unknown ones. -/
def bitRng (k : Nat) (x y : Int × Int) : Int × Int :=
  bif iLe 0 x.1 && iLe 0 y.1 then
    bif Nat.beq k 15 then (0, iMin (iMin x.2 y.2) (W - 1))
    else bif iLe x.2 1 && iLe y.2 1 then (0, 1) else (0, W - 1)
  else (0, W - 1)

/-- Bounds of operator `k`, from its second operand and the bounds of both. -/
def opRng (k : Nat) (b : T) (x y : Int × Int) : Int × Int :=
  bif Nat.ble k 9 then bif Nat.ble 2 k && Nat.ble k 4 then (0, A - 1) else (0, W - 1)
  else bif Nat.beq k 11 then divRng b x y
  else bif Nat.beq k 12 then modRng x y
  else bif Nat.beq k 10 then mulRng x y
  else bif Nat.ble k 14 then (0, 1)
  else bitRng k x y

/-- An interval that contains the term's value in every environment. -/
def T.rng : T → Int × Int
  | num n => (n, n)
  | lin c a r =>
    let x := a.rng; let y := r.rng
    bif iLe 0 c then (c * x.1 + y.1, c * x.2 + y.2) else (c * x.2 + y.1, c * x.1 + y.2)
  | op k a b => opRng k b a.rng b.rng

/-- Whether the bounds alone show that the term is a word. -/
def T.fits (t : T) : Bool := let r := t.rng; iLe 0 r.1 && iLe r.2 (W - 1)

/-! ## Constructors that simplify -/

/-- Whether `m` divides every coefficient and the constant. -/
def T.divisible (m : Int) : T → Bool
  | num n => iEq (n % m) 0
  | lin c _ r => iEq (c % m) 0 && r.divisible m
  | _ => iEq (1 % m) 0

/-- The quotient of a `divisible` term. -/
def T.quot (m : Int) : T → T
  | num n => .num (n / m)
  | lin c a r => .lin (c / m) a (r.quot m)
  | a => .atom a

/-- `t` without the summands and the part of the constant that `m` divides. -/
def T.residue (m : Int) : T → T
  | num n => .num (n % m)
  | lin c a r => bif iEq (c % m) 0 then r.residue m else .lin c a (r.residue m)
  | a => .atom a

/-- The greatest common divisor of `g`, every coefficient and the constant. -/
def T.content (g : Nat) : T → Nat
  | num n => Nat.gcd n.natAbs g
  | lin c _ r => r.content (Nat.gcd c.natAbs g)
  | _ => 1

/-- `a % m` for a numeral `m > 0`. A factor that `a` and `m` share moves out of the remainder, so that the low bits of a
shifted word are the shifted low bits. -/
def T.mkModN (a : T) (m : Int) : T :=
  let r := a.residue m
  let b := r.rng
  bif iLe 0 b.1 && iLe b.2 (m - 1) then r else
    -- The residue is smaller only if nothing large was reduced away.
    let x := a.rng
    bif iLe 0 x.1 && iLe x.2 (m - 1) then a else
      let g := r.content m.natAbs
      bif Nat.ble g 1 then .atom (.mod r (.num m))
      else T.scale (.ofNat g) (.atom (.mod (r.quot (.ofNat g)) (.num (m / .ofNat g))))

/-- `a / m` for a numeral `m > 0`, without a factor that they share. -/
def T.divN (a : T) (m : Int) : T :=
  let b := a.rng
  bif iLe 0 b.1 && iLe b.2 (m - 1) then .num 0
  else bif a.divisible m then a.quot m
  else
    let r := a.residue m
    let c := r.rng
    -- `a = m·q + r` with `0 ≤ r < m`
    let d := T.sub a r
    bif iLe 0 c.1 && iLe c.2 (m - 1) && d.divisible m then d.quot m else
      let g := a.content m.natAbs
      bif Nat.ble g 1 then .atom (.div a (.num m)) else .atom (.div (a.quot (.ofNat g)) (.num (m / .ofNat g)))

/-- `T.divN`, where a quotient of a quotient is one quotient: `(y / n + z) / m` is `(y + n·z) / (n·m)`. -/
def T.mkDivN (a : T) (m : Int) : T :=
  match a with
  | .lin c (.div y (.num n)) (.num z) =>
    bif iEq c 1 && iLe 1 n then T.divN (T.addNum (n * z) y) (n * m) else T.divN a m
  | _ => T.divN a m

def T.mkDiv (a b : T) : T :=
  match b with
  | .num m => bif iLe 1 m then T.mkDivN a m else .atom (.div a b)
  | _ => .atom (.div a b)

def T.mkMod (a b : T) : T :=
  match b with
  | .num m => bif iLe 1 m then T.mkModN a m else .atom (.mod a b)
  | _ => .atom (.mod a b)

/-- The integer product. Numerals multiply through; other factors are ordered. -/
def T.mkMul (a b : T) : T :=
  match a, b with
  | .num n, _ => T.scale n b
  | _, .num n => T.scale n a
  | _, _ => match T.cmp a b with
    | .gt => .atom (.mul b a)
    | _ => .atom (.mul a b)

/-- `1` if `a < 0`. -/
def T.mkNeg (a : T) : T :=
  let r := a.rng
  bif iLe 0 r.1 then .num 0 else bif iLe r.2 (-1) then .num 1 else .atom (.neg a)

/-- `a < b` as one or zero. -/
def T.mkLt (a b : T) : T := T.mkNeg (T.sub a b)

/-- The atom for `a = 0`. The sign is chosen so that `a = b` and `b = a` are one term. -/
def T.iszAtom (a : T) : T :=
  match a with
  | .lin c _ _ => .atom (.isz (bif iLe 0 c then a else T.scale (-1) a))
  | _ => .atom (.isz a)

/-- `1` if `a = 0`. Tests of a quotient or of the bits above a width become comparisons, and a remainder that is zero only
if the dividend is becomes the dividend. A truth value that is tested for one is itself. -/
def T.mkIsz (a : T) : T :=
  let r := a.rng
  bif iLe 1 r.1 || iLe r.2 (-1) then .num 0
  else match a with
  | .num _ => .num 1
  | .lin c x (.num z) =>
    bif iEq z 0 && !iEq c 0 then
      match x with
      | .div y (.num m) => bif iLe 1 m && iLe 0 y.rng.1 then T.mkNeg (T.sub y (.num m)) else .atom (.isz (.atom x))
      | .mod y (.num m) => let r := y.rng
        bif iLe (1 - m) r.1 && iLe r.2 (m - 1) then T.iszAtom y else .atom (.isz (.atom x))
      | .neg _ | .isz _ => T.sub (.num 1) (.atom x)
      | _ => .atom (.isz (.atom x))
    else match x with
    | .neg _ | .isz _ => bif iEq z (-c) && !iEq c 0 then .atom x else T.iszAtom a
    | _ => T.iszAtom a
  | .lin .. => T.iszAtom a
  | _ => .atom (.isz (.atom a))

def T.mkEq (a b : T) : T := T.mkIsz (T.sub a b)

/-- `1` if `a` is not zero. -/
def T.toBool (a : T) : T := T.sub (.num 1) (T.mkIsz a)

/-- Whether a term is one or zero in every environment. -/
def T.isBool (a : T) : Bool := let r := a.rng; iLe 0 r.1 && iLe r.2 1

/-- `c·(y mod m) + c·m·(y div m)` becomes `c·y`. Splitting a word into limbs and joining them gives back the word. -/
def T.joinMod (t : T) : T → T
  | lin c (.mod y (.num m)) r =>
    let t := T.joinMod t r
    bif iLe 1 m then
      let q := T.mkDivN y m
      match q with
      | .lin _ a (.num _) => match T.find a t with
        | some d => bif iEq d (c * m) then T.axpy c y (T.addAtom (-c) (.mod y (.num m)) (T.axpy (-d) q t)) else t
        | none => t
      | _ => t
    else t
  | lin _ _ r => T.joinMod t r
  | _ => t
where
  /-- The coefficient of an atom. -/
  T.find (a : T) : T → Option Int
    | lin c b r => bif T.same a b then some c else T.find a r
    | _ => none

def T.join (t : T) : T := T.joinMod t t

end BarchanVerify.Prove

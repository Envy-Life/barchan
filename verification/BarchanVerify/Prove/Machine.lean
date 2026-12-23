import BarchanVerify.Prove.Ops
import BarchanVerify.Proof.DecodeTree
import BarchanVerify.Spec

/-!
# The symbolic machine (RFC 0033)

Runs one frame of `Evm.step` on terms. Program counters, memory offsets and jump targets must be numerals, so a
loop runs as often as its condition can hold on the path, through its actual back edge. A loop that no path
condition bounds exhausts the budget, and the proof fails.
-/

namespace BarchanVerify.Prove

open Evm Proof.DecodeTree

/-- One memory write. -/
inductive Cell where
  | word (off : Nat) (t : T)
  /-- `len` bytes of the code from `off`. -/
  | code (dst off len : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- A stretch of output bytes. -/
inductive Piece where
  | word (t : T)
  | byte (b : Nat)
  | code (off len : Nat)
  deriving Repr, Inhabited, DecidableEq

structure SLog where
  topics : List T
  data : List Piece
  deriving Repr, Inhabited, DecidableEq

/-- Storage writes and logs, newest first. -/
structure Effects where
  writes : List (T × T)
  logs : List SLog
  deriving Repr, Inhabited, DecidableEq

structure SState where
  pc : Nat
  stack : List T
  memory : List Cell
  effects : Effects
  deriving Repr, Inhabited, DecidableEq

def SState.init : SState := ⟨0, [], [], ⟨[], []⟩⟩

def sameList {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: r => f a b && sameList f l r
  | _, _ => false

def Cell.same : Cell → Cell → Bool
  | .word o t, .word p u => Nat.beq o p && T.same t u
  | .code a b c, .code d e f => Nat.beq a d && Nat.beq b e && Nat.beq c f
  | _, _ => false

def Piece.same : Piece → Piece → Bool
  | .word t, .word u => T.same t u
  | .byte a, .byte b => Nat.beq a b
  | .code a b, .code c d => Nat.beq a c && Nat.beq b d
  | _, _ => false

/-- Whether two states agree on everything but the words on the stack. -/
def SState.sameRest (s t : SState) : Bool :=
  Nat.beq s.pc t.pc && sameList Cell.same s.memory t.memory &&
    sameList (fun a b => T.same a.1 b.1 && T.same a.2 b.2) s.effects.writes t.effects.writes &&
    sameList (fun a b => sameList T.same a.topics b.topics && sameList Piece.same a.data b.data)
      s.effects.logs t.effects.logs

inductive Ending where
  | ret (data : List Piece)
  | revert (data : List Piece)
  deriving Repr, Inhabited, DecidableEq

/-! ## Memory -/

/-- Byte `i` of a numeral word. -/
def byteAtN (n : Nat) (i : Nat) : Nat := n / 256 ^ (31 - i) % 256

/-- The byte at `a`, if it is known. -/
def memByte : List Cell → Nat → Option Nat
  | [], _ => some 0
  | .word o t :: m, a =>
    bif Nat.ble o a && Nat.blt a (o + 32) then
      match t with
      | .num (.ofNat n) => some (byteAtN n (a - o))
      | _ => none
    else memByte m a
  | .code d _ l :: m, a => bif Nat.ble d a && Nat.blt a (d + l) then none else memByte m a

/-- The word at `off`, if one write made all of it or none touched it. -/
def memExact : List Cell → Nat → Option T
  | [], _ => some (.num 0)
  | .word o t :: m, off =>
    bif Nat.beq o off then some t
    else bif Nat.ble (o + 32) off || Nat.ble (off + 32) o then memExact m off else none
  | .code d _ l :: m, off => bif Nat.ble (d + l) off || Nat.ble (off + 32) d then memExact m off else none

/-- `n` known bytes from `a`, after the bytes `acc` stands for. -/
def memBytes (m : List Cell) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | n + 1, a, acc => match memByte m a with
    | some b => memBytes m n (a + 1) (acc * 256 + b)
    | none => none

def memWord (m : List Cell) (off : Nat) : Option T :=
  match memExact m off with
  | some t => some t
  | none => match memBytes m 32 off 0 with
    | some n => some (.num (.ofNat n))
    | none => none

/-- The copied code that starts at `a`, if it was written last. -/
def memCode : List Cell → Nat → Option (Nat × Nat)
  | .code d o l :: _, a => bif Nat.beq d a then some (o, l) else none
  | _, _ => none

/-- The bytes `[off, off + len)`. The first argument bounds the pieces. -/
def readPieces (m : List Cell) : Nat → Nat → Nat → Option (List Piece)
  | _, _, 0 => some []
  | 0, _, _ => none
  | n + 1, off, len =>
    match bif Nat.ble 32 len then memExact m off else none with
    | some t => (readPieces m n (off + 32) (len - 32)).map (.word t :: ·)
    | none =>
      match memByte m off with
      | some b => (readPieces m n (off + 1) (len - 1)).map (.byte b :: ·)
      | none => match memCode m off with
        | some (o, l) => bif Nat.ble 1 l && Nat.ble l len then
            (readPieces m n (off + l) (len - l)).map (.code o l :: ·) else none
        | none => none

/-- The words `[off, off + 32·n)`, as writes from `dst`. -/
def readWords (m : List Cell) : Nat → Nat → Nat → Option (List Cell)
  | 0, _, _ => some []
  | n + 1, off, dst => match memWord m off, readWords m n (off + 32) (dst + 32) with
    | some t, some r => some (.word dst t :: r)
    | _, _ => none

/-- The constructor arguments' words from word `i`, as writes from `dst`. -/
def argWords : Nat → Nat → Nat → List Cell
  | 0, _, _ => []
  | n + 1, i, dst => .word dst (.atom (.arg i)) :: argWords n (i + 1) (dst + 32)

/-! ## Storage keys -/

/-- Which words the separation assumption is about: mapping keys, and the slots that fields start at. -/
structure Names where
  keys : List T
  roots : List Int
  /-- The account is new, so its storage starts at zero. -/
  fresh : Bool
  deriving Repr, Inhabited

def hasT (a : T) : List T → Bool
  | [] => false
  | b :: l => T.same a b || hasT a l

def hasI (a : Int) : List Int → Bool
  | [] => false
  | b :: l => iEq a b || hasI a l

/-- Whether the assumption speaks about a mapping's slot: a root, or an entry of a root under a named key. -/
def Names.parent (N : Names) : T → Bool
  | .num r => hasI r N.roots
  | .lin c (.kec k (.num r)) (.num z) => iEq c 1 && iEq z 0 && hasT k N.keys && hasI r N.roots
  | _ => false

/-- The key and mapping of an entry that the assumption speaks about. -/
def Names.entry (N : Names) : T → Option (T × T)
  | .lin c (.kec k p) (.num z) =>
    bif iEq c 1 && iEq z 0 && hasT k N.keys && N.parent p then some (k, p) else none
  | _ => none

section
variable {C R : Type} (O : Ops C R) (N : Names)

def decideEq (Γ : Ctx) (a b : T) (c : C) (k : Ctx → Bool → C → R) : R :=
  bif T.same a b then k Γ true c else truth O 8 Γ (T.mkEq a b) c k

/-- Continues with whether two slots are the same. The first argument bounds nesting. -/
def slotEq : Nat → Ctx → T → T → C → (Ctx → Bool → C → R) → R
  | 0, Γ, a, b, c, k => decideEq O Γ a b c k
  | n + 1, Γ, a, b, c, k =>
    bif T.same a b then k Γ true c else
    match N.entry a, N.entry b with
    | some (x, p), some (y, q) =>
      slotEq n Γ p q c fun Γ e c => bif e then decideEq O Γ x y c k else k Γ false c
    | some _, none => match b with
      | .num r => bif hasI r N.roots then k Γ false c else decideEq O Γ a b c k
      | _ => decideEq O Γ a b c k
    | none, some _ => match a with
      | .num r => bif hasI r N.roots then k Γ false c else decideEq O Γ a b c k
      | _ => decideEq O Γ a b c k
    | none, none => decideEq O Γ a b c k

/-- Reads a slot after some writes, newest first. -/
def readSlot (key : T) : List (T × T) → Ctx → C → (Ctx → T → C → R) → R
  | [], Γ, c, k => k Γ (bif N.fresh then .num 0 else .atom (.sload key)) c
  | (s, v) :: w, Γ, c, k =>
    slotEq O N 3 Γ key s c fun Γ e c => bif e then k Γ v c else readSlot key w Γ c k

/-! ## One instruction -/

/-- `2ᵏ` if `m = 2ᵏ - 1`. -/
def lowMask (m : Int) : Option Int :=
  match m with
  | .ofNat n => bif Nat.beq (Nat.land n (n + 1)) 0 then some (.ofNat (n + 1)) else none
  | _ => none

/-- `a & m` if the ones in `m` are contiguous: with `p = 2ˢ` for the lowest one, `p·(a / p % 2ᵏ)`. -/
def T.field (a : T) (m : Int) : Option T :=
  let p : Int := .ofNat (Nat.gcd m.natAbs (2 ^ 256))
  match lowMask (p - 1), lowMask (m / p) with
  | some _, some q => some (T.scale p (T.mkModN (T.mkDivN a p) q))
  | _, _ => none

/-- `a & m` for a mask whose ones or whose zeros are contiguous, else the bitwise atom. -/
def T.mask (a : T) (m : Int) : T :=
  match T.field a m with
  | some t => t
  | none => match T.field a (W - 1 - m) with
    | some t => T.sub a t
    | none => T.mkAnd a (.num m)

/-- The word `a`, as a truth value if it is known to be at most one. -/
def asBool (Γ : Ctx) (a : T) (c : C) (k : Ctx → T → C → R) : R :=
  match a with
  | .num _ => k Γ a c
  | _ => bif a.isBool then k Γ a c else
    O.known Γ (.ge (T.sub (.num 1) a)) c fun Γ y c => k Γ (bif y then T.toBool a else a) c

/-- `f a b` for `f` one of `T.mkAnd` and `T.mkOr`, which simplify truth values. -/
def asBools (f : T → T → T) (Γ : Ctx) (a b : T) (c : C) (k : Ctx → T → C → R) : R :=
  asBool O Γ a c fun Γ a c => bif a.isBool then asBool O Γ b c fun Γ b c => k Γ (f a b) c else k Γ (f a b) c

def opAnd (Γ : Ctx) (a b : T) (c : C) (k : Ctx → T → C → R) : R :=
  match a, b with
  | .num x, .num y => k Γ (.num (ofW (toW x &&& toW y))) c
  | .num x, _ => k Γ (T.mask b x) c
  | _, .num y => k Γ (T.mask a y) c
  | _, _ => asBools O T.mkAnd Γ a b c k

/-- The largest power of two that divides `a`, if it is not one. -/
def shiftOf (a : T) : Option Int :=
  let p := a.content (2 ^ 256)
  bif Nat.ble p 1 then none else lowMask (.ofNat (p - 1))

/-- Continues with whether `b` is known to be below a power of two that divides `a`, so that they share no bits. -/
def apart (Γ : Ctx) (a b : T) (c : C) (k : Ctx → Bool → C → R) : R :=
  match shiftOf a with
  | some p => O.known Γ (.ge (T.sub (.num (p - 1)) b)) c k
  | none => k Γ false c

/-- `a | b`: a sum when the operands share no bits. -/
def opOr (Γ : Ctx) (a b : T) (c : C) (k : Ctx → T → C → R) : R :=
  let plain := fun Γ c => asBools O T.mkOr Γ a b c k
  bif a.isBool && b.isBool then plain Γ c else
  match a, b with
  | .num _, _ => plain Γ c
  | _, .num _ => plain Γ c
  | _, _ => apart O Γ a b c fun Γ y c => bif y then k Γ (T.join (T.add a b)) c else
    apart O Γ b a c fun Γ y c => bif y then k Γ (T.join (T.add a b)) c else plain Γ c

/-- The signed value of a word. -/
def T.signed (a : T) : T :=
  T.add a (T.scale (-W) (T.sub (.num 1) (T.mkLt a (.num (2 ^ 255)))))

/-- The low `bits` bits of a word, read as a two's complement number and extended to a word. -/
def T.extend (bits : Nat) (a : T) : T :=
  let low := T.mkModN a (.ofNat (2 ^ bits))
  T.add low (T.scale (W - .ofNat (2 ^ bits)) (T.sub (.num 1) (T.mkLt low (.num (.ofNat (2 ^ (bits - 1)))))))

/-- Straight-line code up to the next jump, the frame's end or the next `JUMPDEST`. -/
inductive Block where
  | step (i : Instr) (b : Block)
  | jump
  /-- `next` is where the code goes on if the jump is not taken. -/
  | jumpi (next : Nat)
  | fall (next : Nat)
  | halt (i : Instr)
  deriving Inhabited

inductive BlockTree where
  | leaf
  | node (pc : Nat) (b : Block) (left right : BlockTree)
  deriving Inhabited

def BlockTree.find : BlockTree → Nat → Option Block
  | .leaf, _ => none
  | .node k b l r, pc => bif Nat.beq pc k then some b else bif Nat.blt pc k then l.find pc else r.find pc

/-- What a frame's code and its position in memory give. -/
structure Code where
  /-- The blocks, by the program counter they start at. -/
  blocks : BlockTree
  dests : DestTree
  /-- Length of the known code. In a constructor its arguments follow. -/
  length : Nat
  creation : Bool
  /-- Words that the code keeps as data and copies to memory, by where they start. `solc` puts a constant that it needs
  more than once there, such as an event's topic. -/
  words : List (Nat × Nat)

def Code.word (P : Code) (off : Nat) : Option Nat := go P.words
where
  go : List (Nat × Nat) → Option Nat
    | [] => none
    | (o, w) :: l => bif Nat.beq o off then some w else go l

/-- The size of an instruction in the code. -/
def width : Instr → Nat
  | .push n _ => n + 1
  | _ => 1

def isJump : Instr → Bool
  | .jump | .jumpi => true
  | _ => false

/-- Whether the block is what the code holds from `pc` on. -/
def Block.isAt (look : Nat → Option Instr) (pc : Nat) : Block → Bool
  | .step i b => (match look pc with | some j => decide (i = j) | none => false) && !isJump i && b.isAt look (pc + width i)
  | .jump => match look pc with | some .jump => true | _ => false
  | .jumpi next => (match look pc with | some .jumpi => true | _ => false) && Nat.beq next (pc + 1)
  | .fall next => Nat.beq next pc
  | .halt i => (match look pc with | some j => decide (i = j) | none => false) && !isJump i

def Block.size : Block → Nat
  | .step _ b => b.size + 1
  | _ => 1

def BlockTree.all (f : Nat → Block → Bool) : BlockTree → Bool
  | .leaf => true
  | .node pc b l r => f pc b && l.all f && r.all f

/-- The instruction at `pc`. In creation code, unknown arguments follow, so the last bytes do not count. -/
def Code.look (P : Code) (t : InstrTree) (pc : Nat) : Option Instr :=
  bif P.creation then (bif Nat.ble (pc + 33) P.length then t.lookup pc else none) else t.lookup pc

/-- Whether `P` is the code `bytes`, whose instructions are `t`. No block is longer than `long`. -/
def Code.ok (P : Code) (bytes : List UInt8) (t : InstrTree) (long : Nat) : Bool :=
  checkDecode bytes 0 0 t.toList P.dests.toList && Nat.beq bytes.length P.length &&
    P.words.all (fun (o, w) => Nat.ble (o + 32) bytes.length && Nat.beq (Spec.beNat ((bytes.drop o).take 32)) w) &&
    P.blocks.all fun pc b => b.isAt (P.look t) pc && Nat.ble b.size long

variable (P : Code)

/-! Each instruction is its own small definition: the kernel copies a definition's whole body whenever it unfolds it. -/

abbrev Next (C R : Type) := Ctx → List T → List Cell → Effects → C → R
abbrev Stop (C R : Type) := Ctx → Effects → Ending → C → R

namespace X

variable (Γ : Ctx) (pc : Nat) (s : List T) (m : List Cell) (e : Effects) (c : C) (k : Next C R) (stop : Stop C R)

/-- `pc` is where the block starts. -/
def bad (what : String) : R := O.fail (.unsupported what pc) Γ c
def notConst : R := bad O Γ pc c "an instruction on a word that is not constant"
def short : R := bad O Γ pc c "stack depth"
def push (r : List T) (Γ : Ctx) (t : T) (c : C) : R := k Γ (t :: r) m e c
def word (r : List T) (t : T) : R := O.word Γ t c (push m e k r)

/-- Pushes a word on a stack that may be full. -/
def fresh (t : T) : R := bif Nat.blt s.length 1024 then push m e k s Γ t c else short O Γ pc c

/-- An instruction whose result is a word for any two words. -/
def two (f : T → T → T) : R :=
  match s with
  | a :: b :: r => push m e k r Γ (f a b) c
  | _ => short O Γ pc c

/-- One whose result wraps. -/
def wrap (f : T → T → T) : R :=
  match s with
  | a :: b :: r => word O Γ m e c k r (f a b)
  | _ => short O Γ pc c

def one (f : T → T) : R :=
  match s with
  | a :: r => push m e k r Γ (f a) c
  | _ => short O Γ pc c

/-- `a % d`, where a zero modulus gives zero. -/
def modulo (r : List T) (a d : T) : R :=
  match d with
  | .num n => push m e k r Γ (bif iLe 1 n then T.mkModN a n else .num 0) c
  | _ => decideEq O Γ d (.num 0) c fun Γ z c => push m e k r Γ (bif z then .num 0 else T.mkMod a d) c

def mod : R :=
  match s with
  | a :: d :: r => modulo O Γ m e c k r a d
  | _ => short O Γ pc c

def modOf (f : T → T → T) : R :=
  match s with
  | a :: b :: d :: r => modulo O Γ m e c k r (f a b) d
  | _ => short O Γ pc c

def exp : R :=
  match s with
  | .num (.ofNat a) :: .num (.ofNat n) :: r =>
    bif Nat.ble n 256 then push m e k r Γ (.num (.ofNat (a ^ n % 2 ^ 256))) c else bad O Γ pc c "a large power"
  | _ => notConst O Γ pc c

/-- An instruction whose result depends on what is known. -/
def ask (f : Ctx → T → T → C → (Ctx → T → C → R) → R) : R :=
  match s with
  | a :: b :: r => f Γ a b c (push m e k r)
  | _ => short O Γ pc c

/-- `±(f |a| |b|)` for the signed values of two words, where `same` tells the sign of the result from theirs. -/
def signedOp (f : T → T → T) (sign : Bool → Bool → Bool) : R :=
  match s with
  | a :: b :: r => decideEq O Γ b (.num 0) c fun Γ z c =>
      bif z then push m e k r Γ (.num 0) c else
        truth O 8 Γ (T.mkLt a (.num (2 ^ 255))) c fun Γ x c => truth O 8 Γ (T.mkLt b (.num (2 ^ 255))) c fun Γ y c =>
          let q := f (bif x then a else T.sub (.num W) a) (bif y then b else T.sub (.num W) b)
          word O Γ m e c k r (bif sign x y then q else T.scale (-1) q)
  | _ => short O Γ pc c

def slt (a b : T) : T := T.mkLt a.signed b.signed
def not (a : T) : T := T.sub (.num (W - 1)) a

/-- An instruction whose first operand is a known natural number. -/
def known (f : Nat → T → List T → R) : R :=
  match s with
  | .num (.ofNat n) :: a :: r => f n a r
  | _ => notConst O Γ pc c

def shl (n : Nat) (a : T) (r : List T) : R :=
  bif Nat.blt n 256 then word O Γ m e c k r (T.scale (.ofNat (2 ^ n)) a) else push m e k r Γ (.num 0) c

def shr (n : Nat) (a : T) (r : List T) : R :=
  push m e k r Γ (bif Nat.blt n 256 then T.mkDivN a (.ofNat (2 ^ n)) else .num 0) c

def sar (n : Nat) (a : T) (r : List T) : R :=
  word O Γ m e c k r (T.mkDivN a.signed (.ofNat (2 ^ (bif Nat.ble n 255 then n else 255))))

def byte (i : Nat) (a : T) (r : List T) : R :=
  push m e k r Γ (bif Nat.blt i 32 then T.mkModN (T.mkDivN a (.ofNat (2 ^ (8 * (31 - i))))) 256 else .num 0) c

def signextend (i : Nat) (a : T) (r : List T) : R :=
  push m e k r Γ (bif Nat.blt i 31 then T.extend (8 * (i + 1)) a else a) c

def keccak : R :=
  match s with
  | .num (.ofNat o) :: .num (.ofNat 64) :: r =>
    match memWord m o, memWord m (o + 32) with
    | some a, some b => push m e k r Γ (.atom (.kec a b)) c
    | _, _ => bad O Γ pc c "a hash of unknown memory"
  | _ => bad O Γ pc c "a hash of other than two words"

def calldataload : R :=
  match s with
  | .num (.ofNat o) :: r => push m e k r Γ (bif P.creation then .num 0 else .atom (.cd o)) c
  | _ => notConst O Γ pc c

def codecopy : R :=
  match s with
  | .num (.ofNat d) :: .num (.ofNat o) :: .num (.ofNat n) :: r =>
    let to := fun (w : List Cell) => k Γ r (w ++ m) e c
    bif Nat.ble (o + n) P.length then to (match bif Nat.beq n 32 then P.word o else none with
      | some w => [.word d (.num (.ofNat w))]
      | none => bif Nat.beq n 0 then [] else [.code d o n])
    else bif P.creation && Nat.beq o P.length && Nat.beq (n % 32) 0 then to (argWords (n / 32) 0 d)
    else bad O Γ pc c "a copy of other code"
  | _ => notConst O Γ pc c

def pop : R :=
  match s with
  | _ :: r => k Γ r m e c
  | _ => short O Γ pc c

def mload : R :=
  match s with
  | .num (.ofNat o) :: r => match memWord m o with
    | some t => push m e k r Γ t c
    | none => bad O Γ pc c "a load of unknown memory"
  | _ => notConst O Γ pc c

def sload : R :=
  match s with
  | a :: r => readSlot O N a e.writes Γ c (push m e k r)
  | _ => short O Γ pc c

def sstore : R :=
  match s with
  | a :: v :: r => k Γ r m ⟨(a, v) :: e.writes, e.logs⟩ c
  | _ => short O Γ pc c

def mstore : R :=
  match s with
  | .num (.ofNat o) :: v :: r => k Γ r (.word o v :: m) e c
  | _ => notConst O Γ pc c

def mcopy : R :=
  match s with
  | .num (.ofNat d) :: .num (.ofNat o) :: .num (.ofNat n) :: r =>
    bif Nat.beq (n % 32) 0 then
      match readWords m (n / 32) o d with
      | some w => k Γ r (w ++ m) e c
      | none => bad O Γ pc c "a copy of unknown memory"
    else bad O Γ pc c "a copy of part of a word"
  | _ => notConst O Γ pc c

def lit (v : Word) : R :=
  bif Nat.blt s.length 1024 then k Γ (.num (ofW v) :: s) m e c
  else short O Γ pc c

def dup (n : Nat) : R :=
  match s[n - 1]? with
  | some a => fresh O Γ pc s m e c k a
  | none => short O Γ pc c

def swap (n : Nat) : R :=
  match s with
  | a :: r => match s[n]? with
    | some b => k Γ (b :: r.set (n - 1) a) m e c
    | none => short O Γ pc c
  | _ => short O Γ pc c

def log (n : Nat) : R :=
  match s with
  | .num (.ofNat o) :: .num (.ofNat l) :: r =>
    bif Nat.ble n r.length then
      match readPieces m (l + 1) o l with
      | some d => k Γ (r.drop n) m ⟨e.writes, ⟨r.take n, d⟩ :: e.logs⟩ c
      | none => bad O Γ pc c "a log of unknown memory"
    else short O Γ pc c
  | _ => notConst O Γ pc c

def halt (f : List Piece → Ending) : R :=
  match s with
  | .num (.ofNat o) :: .num (.ofNat l) :: _ => match readPieces m (l + 1) o l with
    | some d => stop Γ e (f d) c
    | none => bad O Γ pc c "a result from unknown memory"
  | _ => notConst O Γ pc c

end X

/-- The report finds out which opcode it is. -/
def unknownOp : String := "an opcode outside the supported fragment"

open X in
/-- Runs one instruction that goes on to the next, and continues with the new stack, memory and effects. -/
def exec (Γ : Ctx) (pc : Nat) (s : List T) (m : List Cell) (e : Effects) (i : Instr) (c : C) (k : Next C R) : R :=
  match i with
  | .add => wrap O Γ pc s m e c k T.add
  | .mul => wrap O Γ pc s m e c k T.mkMul
  | .sub => wrap O Γ pc s m e c k T.sub
  | .div => two O Γ pc s m e c k T.mkDiv
  | .sdiv => signedOp O Γ pc s m e c k T.mkDiv fun x y => bif x then y else !y
  | .mod => mod O Γ pc s m e c k
  | .smod => signedOp O Γ pc s m e c k T.mkMod fun x _ => x
  | .addmod => modOf O Γ pc s m e c k T.add
  | .mulmod => modOf O Γ pc s m e c k T.mkMul
  | .exp => exp O Γ pc s m e c k
  | .lt => two O Γ pc s m e c k T.mkLt
  | .gt => two O Γ pc s m e c k fun a b => T.mkLt b a
  | .eq => two O Γ pc s m e c k T.mkEq
  | .slt => two O Γ pc s m e c k slt
  | .sgt => two O Γ pc s m e c k fun a b => slt b a
  | .iszero => one O Γ pc s m e c k T.mkIsz
  | .and => ask O Γ pc s m e c k (opAnd O)
  | .or => ask O Γ pc s m e c k (opOr O)
  | .xor => two O Γ pc s m e c k T.mkXor
  | .not_ => one O Γ pc s m e c k not
  | .shl => known O Γ pc s c (shl O Γ m e c k)
  | .shr => known O Γ pc s c (shr Γ m e c k)
  | .sar => known O Γ pc s c (sar O Γ m e c k)
  | .byte => known O Γ pc s c (byte Γ m e c k)
  | .signextend => known O Γ pc s c (signextend Γ m e c k)
  | .keccak256 => keccak O Γ pc s m e c k
  | .address => fresh O Γ pc s m e c k (.atom .self)
  | .callvalue => fresh O Γ pc s m e c k (.atom .value)
  | .calldataload => calldataload O P Γ pc s m e c k
  | .calldatasize => fresh O Γ pc s m e c k (bif P.creation then .num 0 else .atom .cdsize)
  | .caller => fresh O Γ pc s m e c k (.atom .caller)
  | .origin => fresh O Γ pc s m e c k (.atom .origin)
  | .codesize => fresh O Γ pc s m e c k
      (bif P.creation then T.addNum (.ofNat P.length) (.atom .argsize) else .num (.ofNat P.length))
  | .codecopy => codecopy O P Γ pc s m e c k
  | .pop => pop O Γ pc s m e c k
  | .mload => mload O Γ pc s m e c k
  | .sload => sload O N Γ pc s m e c k
  | .sstore => sstore O Γ pc s m e c k
  | .mstore => mstore O Γ pc s m e c k
  | .mcopy => mcopy O Γ pc s m e c k
  | .jumpdest => k Γ s m e c
  | .push _ v => lit O Γ pc s m e c k v
  | .dup n => dup O Γ pc s m e c k n
  | .swap n => swap O Γ pc s m e c k n
  | .log n => log O Γ pc s m e c k n
  | .unsupported _ => bad O Γ pc c unknownOp
  | _ => bad O Γ pc c "an instruction outside the supported fragment"

open X in
/-- Runs an instruction that ends the frame. -/
def finish (Γ : Ctx) (pc : Nat) (s : List T) (m : List Cell) (e : Effects) (i : Instr) (c : C) (stop : Stop C R) : R :=
  match i with
  | .stop => stop Γ e (.ret []) c
  | .return_ => halt O Γ pc s m e c stop .ret
  | .revert => halt O Γ pc s m e c stop .revert
  | .unsupported _ => bad O Γ pc c unknownOp
  | _ => bad O Γ pc c "a block that does not end"

/-- Where a block hands over. -/
structure Exits (C R : Type) where
  goto : Nat → Next C R
  /-- The target if the jump is taken, the next instruction if not, and the condition. -/
  branch : Nat → Nat → T → Next C R
  stop : Stop C R

def runBlock (Q : Exits C R) (pc : Nat) : Block → Next C R
  | .step i b, Γ, s, m, e, c => exec O N P Γ pc s m e i c (runBlock Q pc b)
  | .fall next, Γ, s, m, e, c => Q.goto next Γ s m e c
  | .halt i, Γ, s, m, e, c => finish O Γ pc s m e i c Q.stop
  | .jump, Γ, s, m, e, c =>
    match s with
    | .num (.ofNat d) :: r => bif P.dests.mem d then Q.goto d Γ r m e c else X.bad O Γ pc c "a jump to no destination"
    | _ => X.bad O Γ pc c "a jump to an unknown destination"
  | .jumpi next, Γ, s, m, e, c =>
    match s with
    | .num (.ofNat d) :: t :: r => Q.branch d next t Γ r m e c
    | _ => X.bad O Γ pc c "a jump to an unknown destination"

/-! ## A whole frame -/

/-- How a conditional jump is taken: plainly, or by joining the paths of a region first. The region's runner gets
the join it must reach. -/
structure Joins (C R : Type) where
  /-- The branch's block, target, next instruction and condition, then the state it leaves. -/
  jumpi : (pc target next : Nat) → T → Ctx → SState → C →
    (plain : C → R) →
    (region : Join SState → C → R) →
    (rest : Join SState → Ctx → C → R) →
    (failed : Ctx → C → R) → R
  /-- A region arrived. -/
  arrive : Join SState → Ctx → SState → C → R
  /-- A region ended the frame instead. -/
  leave : Join SState → Ctx → Effects → Ending → C → R

variable (M : Joins C R)

/-- Whether a block starts where the region ends. -/
def arrived (J : Option (Join SState)) (pc : Nat) (s : List T) : Bool :=
  match J with
  | some j => Nat.beq pc j.pc && Nat.ble j.height s.length
  | none => false

/-- One way of a branch. A region starts with it, so that it does not meet the same branch again. -/
def side (go : Nat → Next C R) (pc target next : Nat) (t : T) (Γ : Ctx) (s : List T) (m : List Cell) (e : Effects)
    (c : C) : R :=
  truth O 16 Γ t c fun Γ v c =>
    bif v then bif P.dests.mem target then go target Γ s m e c else X.bad O Γ pc c "a jump to no destination"
    else go next Γ s m e c

/-- Runs at most `fuel` blocks to the end of the frame, or to the join `J`. `deeper` runs a region from its branch. -/
def runFuel (deeper : Join SState → (pc target next : Nat) → T → Next C R) (stop : Stop C R)
    (J : Option (Join SState)) : Nat → Nat → Next C R
  | 0, _, Γ, _, _, _, c => O.fail .exhausted Γ c
  | n + 1, pc, Γ, s, m, e, c =>
    bif arrived J pc s then
      match J with
      | some j => M.arrive j Γ ⟨pc, s, m, e⟩ c
      | none => O.fail .exhausted Γ c
    else match P.blocks.find pc with
      | none => O.fail (.unsupported "running past the code" pc) Γ c
      | some b => runBlock O N P
          { goto := runFuel deeper stop J n
            branch := fun d next t Γ s m e c => match t with
              | .num _ => side O P (runFuel deeper stop J n) pc d next t Γ s m e c
              | _ => M.jumpi pc d next t Γ ⟨pc, s, m, e⟩ c (side O P (runFuel deeper stop J n) pc d next t Γ s m e)
                (fun j c => deeper j pc d next t Γ s m e c)
                (fun j Γ c => runFuel deeper stop J n j.state.pc Γ j.state.stack j.state.memory j.state.effects c)
                (fun Γ c => stop Γ e (.revert []) c)
            stop } pc b Γ s m e c

/-- `runFuel` with `depth` nested levels of regions, each with its own `fuel`. -/
def runDepth (fuel : Nat) (stop : Option (Join SState) → Stop C R) :
    Nat → Option (Join SState) → Nat → Next C R
  | 0, J => runFuel O N P M (fun _ _ _ _ _ Γ _ _ _ c => O.fail .exhausted Γ c) (stop J) J fuel
  | d + 1, J => runFuel O N P M (fun j pc => side O P (runDepth fuel stop d (some j)) pc) (stop J) J fuel

end

/-! ## Joining paths in the kernel -/

namespace Cert

/-- One subcertificate for each guard that fails while the ones before it hold. -/
def failedGuards (k : Ctx → Cert SState → Bool) : List Lit → Ctx → Cert SState → Bool
  | [], _, .done => true
  | g :: gs, Γ, .br c d => k (g.not :: Γ) c && failedGuards k gs (g :: Γ) d
  | _, _, _ => false

def allKnown (Γ : Ctx) : List Lit → Cert SState → Bool
  | [], .done => true
  | g :: gs, c => must .certificate Γ g c fun Γ c => allKnown Γ gs c
  | _, _ => false

/-- The stacks hold equal words. -/
def eqStack (Γ : Ctx) : List T → List T → Cert SState → (Ctx → Cert SState → Bool) → Bool
  | [], [], c, k => k Γ c
  | a :: l, b :: r, c, k => bif T.same a b then eqStack Γ l r c k else
      must .certificate Γ (.eq (T.sub a b)) c fun Γ c => eqStack Γ l r c k
  | _, _, _, _ => false

def joins : Joins (Cert SState) Bool where
  jumpi _ _ _ _ Γ _ c plain region rest failed :=
    match c with
    | .merge j a b d => region j a && rest j (j.guards.reverse ++ Γ) b && failedGuards failed j.guards Γ d
    | c => plain c
  arrive j Γ s c := s.sameRest j.state && eqStack Γ s.stack j.state.stack c fun Γ c => allKnown Γ j.guards c
  leave j Γ _ e c := match e with
    | .revert [] => withFacts (fun _ _ => false) (j.guards.reverse ++ Γ) c
    | _ => false

end Cert

end BarchanVerify.Prove

import BarchanVerify.Prove.Context

/-! # Terms as a reader sees them (RFC 0033): for the report of a proof that does not go through. -/

namespace BarchanVerify.Prove

private def showInt (n : Int) : String :=
  if n < 0 then "-" ++ pos n.natAbs else pos n.natAbs
where
  pos (n : Nat) : String :=
    let k := Nat.log2 (n + 1)
    if n < 2 ^ 32 then toString n
    else if 2 ^ Nat.log2 n == n then s!"2^{Nat.log2 n}"
    else if 2 ^ k == n + 1 then s!"(2^{k}-1)"
    else "0x" ++ String.ofList (Nat.toDigits 16 n)

partial def T.show : T → String
  | .num n => showInt n
  | .lin c a r =>
    let head := if c == 1 then a.show else if c == -1 then "-" ++ a.show else s!"{showInt c}*{a.show}"
    match r with
    | .num 0 => head
    | .num n => if n < 0 then s!"{head} - {showInt (-n)}" else s!"{head} + {showInt n}"
    | r => s!"{head} + {r.show}"
  | .cd off => if off % 32 == 4 then s!"arg{off / 32}" else s!"calldata[{off}]"
  | .cdsize => "calldatasize"
  | .caller => "caller"
  | .self => "this"
  | .origin => "origin"
  | .value => "value"
  | .arg i => s!"arg{i}"
  | .argsize => "argsize"
  | .sload k => s!"storage[{k.show}]"
  | .kec a b => s!"keccak({a.show}, {b.show})"
  | .mul a b => s!"({a.show})*({b.show})"
  | .div a b => s!"({a.show})/{b.show}"
  | .mod a b => s!"({a.show})%{b.show}"
  | .neg a => s!"[{a.show} < 0]"
  | .isz a => s!"[{a.show} = 0]"
  | .band a b => s!"({a.show} & {b.show})"
  | .bor a b => s!"({a.show} | {b.show})"
  | .bxor a b => s!"({a.show} ^ {b.show})"
  | .op k a b => s!"op{k}({a.show}, {b.show})"

def Lit.show : Lit → String
  | .ge t => t.show ++ " >= 0"
  | .eq t => t.show ++ " = 0"
  | .ne t => t.show ++ " != 0"

/-- The name of an opcode that the machine does not run. -/
def opcodeName (op : Nat) : String :=
  match op with
  | 0x05 => "SDIV" | 0x07 => "SMOD" | 0x08 => "ADDMOD" | 0x09 => "MULMOD" | 0x0a => "EXP" | 0x0b => "SIGNEXTEND"
  | 0x1a => "BYTE" | 0x1b => "SHL" | 0x1c => "SHR" | 0x1d => "SAR" | 0x20 => "KECCAK256" | 0x35 => "CALLDATALOAD"
  | 0x37 => "CALLDATACOPY" | 0x39 => "CODECOPY" | 0x51 => "MLOAD" | 0x52 => "MSTORE" | 0x53 => "MSTORE8"
  | 0x54 => "SLOAD" | 0x55 => "SSTORE" | 0x56 => "JUMP" | 0x57 => "JUMPI" | 0xa0 => "LOG0" | 0xa1 => "LOG1"
  | 0xa2 => "LOG2" | 0xa3 => "LOG3" | 0xa4 => "LOG4" | 0xf3 => "RETURN" | 0xfd => "REVERT"
  | 0x31 => "BALANCE" | 0x3a => "GASPRICE" | 0x3b => "EXTCODESIZE" | 0x3c => "EXTCODECOPY" | 0x3d => "RETURNDATASIZE"
  | 0x3e => "RETURNDATACOPY" | 0x3f => "EXTCODEHASH" | 0x40 => "BLOCKHASH" | 0x41 => "COINBASE" | 0x42 => "TIMESTAMP"
  | 0x43 => "NUMBER" | 0x44 => "PREVRANDAO" | 0x45 => "GASLIMIT" | 0x46 => "CHAINID" | 0x47 => "SELFBALANCE"
  | 0x48 => "BASEFEE" | 0x49 => "BLOBHASH" | 0x4a => "BLOBBASEFEE" | 0x58 => "PC" | 0x59 => "MSIZE" | 0x5a => "GAS"
  | 0x5c => "TLOAD" | 0x5d => "TSTORE" | 0xf0 => "CREATE" | 0xf1 => "CALL" | 0xf2 => "CALLCODE" | 0xf4 => "DELEGATECALL"
  | 0xf5 => "CREATE2" | 0xfa => "STATICCALL" | 0xfe => "INVALID" | 0xff => "SELFDESTRUCT"
  | _ => s!"opcode {op}"

end BarchanVerify.Prove

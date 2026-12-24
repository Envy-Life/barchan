//! The EVM's instructions, by number and by name.

/// Declares each instruction's number, and lists them all with their names.
macro_rules! instructions {
    ($($name:ident = $number:literal,)*) => {
        $(pub const $name: u8 = $number;)*
        /// Those with a name of their own, as EIP-3155 and Anvil spell them.
        const NAMED: &[(u8, &str)] = &[$(($name, stringify!($name)),)*];
    };
}

instructions! {
    STOP = 0x00,
    ADD = 0x01,
    MUL = 0x02,
    SUB = 0x03,
    DIV = 0x04,
    SDIV = 0x05,
    MOD = 0x06,
    SMOD = 0x07,
    ADDMOD = 0x08,
    MULMOD = 0x09,
    EXP = 0x0a,
    SIGNEXTEND = 0x0b,
    LT = 0x10,
    GT = 0x11,
    SLT = 0x12,
    SGT = 0x13,
    EQ = 0x14,
    ISZERO = 0x15,
    AND = 0x16,
    OR = 0x17,
    XOR = 0x18,
    NOT = 0x19,
    BYTE = 0x1a,
    SHL = 0x1b,
    SHR = 0x1c,
    SAR = 0x1d,
    KECCAK256 = 0x20,
    ADDRESS = 0x30,
    BALANCE = 0x31,
    ORIGIN = 0x32,
    CALLER = 0x33,
    CALLVALUE = 0x34,
    CALLDATALOAD = 0x35,
    CALLDATASIZE = 0x36,
    CALLDATACOPY = 0x37,
    CODESIZE = 0x38,
    CODECOPY = 0x39,
    GASPRICE = 0x3a,
    EXTCODESIZE = 0x3b,
    EXTCODECOPY = 0x3c,
    RETURNDATASIZE = 0x3d,
    RETURNDATACOPY = 0x3e,
    EXTCODEHASH = 0x3f,
    BLOCKHASH = 0x40,
    COINBASE = 0x41,
    TIMESTAMP = 0x42,
    NUMBER = 0x43,
    PREVRANDAO = 0x44,
    GASLIMIT = 0x45,
    CHAINID = 0x46,
    SELFBALANCE = 0x47,
    BASEFEE = 0x48,
    BLOBHASH = 0x49,
    BLOBBASEFEE = 0x4a,
    POP = 0x50,
    MLOAD = 0x51,
    MSTORE = 0x52,
    MSTORE8 = 0x53,
    SLOAD = 0x54,
    SSTORE = 0x55,
    JUMP = 0x56,
    JUMPI = 0x57,
    PC = 0x58,
    MSIZE = 0x59,
    GAS = 0x5a,
    JUMPDEST = 0x5b,
    TLOAD = 0x5c,
    TSTORE = 0x5d,
    MCOPY = 0x5e,
    CREATE = 0xf0,
    CALL = 0xf1,
    CALLCODE = 0xf2,
    RETURN = 0xf3,
    DELEGATECALL = 0xf4,
    CREATE2 = 0xf5,
    STATICCALL = 0xfa,
    REVERT = 0xfd,
    INVALID = 0xfe,
    SELFDESTRUCT = 0xff,
}

/// Names that some nodes still give.
const EARLIER: &[(u8, &str)] = &[(KECCAK256, "SHA3"), (PREVRANDAO, "DIFFICULTY")];

// The first and last of those whose names have a number.
pub const PUSH0: u8 = 0x5f;
pub const PUSH1: u8 = 0x60;
pub const PUSH32: u8 = 0x7f;
pub const LOG0: u8 = 0xa0;
pub const LOG4: u8 = 0xa4;

/// The name of `op`, or its hex byte.
pub fn mnemonic(op: u8) -> String {
    match op {
        PUSH0..=PUSH32 => format!("PUSH{}", op - PUSH0),
        0x80..=0x8f => format!("DUP{}", op - 0x7f),
        0x90..=0x9f => format!("SWAP{}", op - 0x8f),
        LOG0..=LOG4 => format!("LOG{}", op - LOG0),
        _ => NAMED.iter().find(|(o, _)| *o == op).map_or_else(|| format!("0x{op:02x}"), |(_, n)| (*n).to_owned()),
    }
}

/// The opcode with this name.
pub fn opcode(name: &str) -> Option<u8> {
    let named = NAMED.iter().chain(EARLIER).find(|(_, n)| *n == name).map(|(o, _)| *o);
    named.or_else(|| (PUSH0..=LOG4).find(|o| mnemonic(*o) == name))
}

pub fn is_create(op: u8) -> bool {
    matches!(op, CREATE | CREATE2)
}

/// Whether `op` starts another frame.
pub fn is_call(op: u8) -> bool {
    is_create(op) || matches!(op, CALL | CALLCODE | DELEGATECALL | STATICCALL)
}

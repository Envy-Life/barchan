//! LANG1-V11: which conversions and operand types compile. Each rule is one declaration, `T r = e;` in Solidity and
//! `let r: T = e;` in Barchan, over the storage fields of `FIELDS`.

/// Which compilers must accept a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Accepts {
    Both,
    Neither,
    /// A deliberate restriction of Barchan.
    OnlySolidity,
}

use Accepts::{Both, Neither, OnlySolidity};

const FIELDS: [(&str, &str); 14] = [
    ("uint8", "u8a"),
    ("uint16", "u16a"),
    ("uint160", "u160"),
    ("uint256", "u256"),
    ("int8", "i8a"),
    ("int16", "i16a"),
    ("int160", "i160"),
    ("address", "who"),
    ("bytes2", "b2"),
    ("bytes4", "b4"),
    ("bytes20", "b20"),
    ("bytes32", "b32"),
    ("bool", "flag"),
    ("E", "e"),
];

pub const RULES: &[(Accepts, &str, &str)] = &[
    // Implicit: widening only, within one signedness.
    (Both, "uint16", "u8a"),
    (Both, "int16", "i8a"),
    (Both, "bytes4", "b2"),
    (Neither, "uint8", "u16a"),
    (Neither, "int8", "i16a"),
    (Neither, "int16", "u8a"),
    (Neither, "uint8", "i8a"),
    (Neither, "uint16", "i8a"),
    (Neither, "bytes2", "b4"),
    (Neither, "uint8", "e"),
    (Neither, "uint8", "flag"),
    (Neither, "address", "u160"),
    (Neither, "uint16", "b2"),
    // Explicit: one of width and signedness at a time, and equal widths across kinds.
    (Both, "uint8", "uint8(u16a)"),
    (Both, "uint8", "uint8(i8a)"),
    (Both, "bytes2", "bytes2(b4)"),
    (Both, "uint16", "uint16(b2)"),
    (Both, "bytes2", "bytes2(u16a)"),
    (Both, "address", "address(u160)"),
    (Both, "address", "address(b20)"),
    (Both, "uint160", "uint160(who)"),
    (Both, "bytes20", "bytes20(who)"),
    (Both, "bytes32", "bytes32(u256)"),
    (Both, "uint8", "uint8(e)"),
    (Both, "E", "E(u16a)"),
    (Neither, "int16", "int16(u8a)"),
    (Neither, "uint16", "uint16(i8a)"),
    (Neither, "uint32", "uint32(b2)"),
    (Neither, "bytes2", "bytes2(u8a)"),
    (Neither, "uint256", "uint256(who)"),
    (Neither, "address", "address(u256)"),
    (Neither, "address", "address(i160)"),
    (Neither, "address", "address(b32)"),
    (Neither, "bytes32", "bytes32(who)"),
    (Neither, "uint8", "uint8(flag)"),
    (Neither, "bool", "bool(u8a)"),
    (Neither, "int8", "int8(e)"),
    // Barchan converts only an unsigned integer to an enum.
    (OnlySolidity, "E", "E(i8a)"),
    // Literals: exact, and only where they fit.
    (Both, "int8", "-128"),
    (Both, "uint8", "255"),
    (Both, "uint8", "300 - 45"),
    (Both, "bytes2", "0x1234"),
    (Both, "address", "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266"),
    (Neither, "uint8", "256"),
    (Neither, "uint8", "255 + 1"),
    (Neither, "uint8", "-1"),
    (Neither, "int8", "128"),
    (Neither, "uint8", "uint8(256)"),
    (Neither, "uint256", "7 / 2"),
    (Neither, "bytes2", "0x12"),
    (Neither, "bytes2", "0x123456"),
    (Neither, "bytes2", "4660"),
    (Neither, "address", "0x1234"),
    // A literal takes the other operand's type in Barchan. Solidity gives 256 the type `uint16` first.
    (OnlySolidity, "uint256", "u8a * 256"),
    // Operators.
    (Both, "int16", "i8a + i16a"),
    (Both, "uint256", "u256 << u8a"),
    (Both, "bool", "who < address(0)"),
    (Both, "bool", "b2 == b4"),
    (Both, "bool", "e < E.B"),
    (Both, "bytes2", "b2 << 8"),
    (Both, "uint8", "~u8a"),
    (Both, "uint8", "flag ? 1 : 2"),
    (Neither, "int16", "i8a + u8a"),
    (Neither, "bool", "i8a == u8a"),
    (Neither, "bool", "u8a == i16a"),
    (Neither, "uint256", "u256 << i8a"),
    (Neither, "uint8", "-u8a"),
    (Neither, "address", "who + 1"),
    (Neither, "bytes2", "b2 + b2"),
    (Neither, "bool", "flag < true"),
    (Neither, "bool", "!u8a"),
    (Neither, "uint8", "u8a & flag"),
    (Neither, "uint8", "flag ? u8a : i8a"),
];

pub fn barchan(ty: &str, value: &str) -> String {
    let fields: String = FIELDS.iter().map(|(ty, name)| format!("    storage {name}: {ty};\n")).collect();
    format!(
        "enum E {{ A, B }}\ncontract Rule layout whole {{\n{fields}    fn f() external view {{ let r: {ty} = {value}; }}\n}}\n"
    )
}

pub fn solidity(ty: &str, value: &str) -> String {
    let fields: String = FIELDS.iter().map(|(ty, name)| format!("    {ty} {name};\n")).collect();
    format!(
        "pragma solidity 0.8.30;\nenum E {{ A, B }}\ncontract Rule {{\n{fields}    function f() external view {{ {ty} r = {value}; }}\n}}\n"
    )
}

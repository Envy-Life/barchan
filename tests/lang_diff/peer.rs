//! The contract on the other side of the random programs' calls: once in Solidity, for the node, and once in Rust, for
//! the interpreter. Neither side of the comparison is Barchan code.

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::interp::{Halt, Host};
use barchan::lang::ir::CallKind;
use barchan::word::to_word;

/// The first contract of Anvil's first account.
pub const ADDRESS: &str = "0x5fbdb2315678afecb367f032d93f642f64180aa3";

/// Its slot is far from those of the programs, which delegate to it too.
pub const SOLIDITY: &str = r#"pragma solidity 0.8.30;
contract Peer {
    event Poked(address who, uint256 value, uint256 n);
    function bump() private returns (uint256 n) { assembly { n := add(sload(0x9ee7), 1) sstore(0x9ee7, n) } }
    receive() external payable { }
    function echo(bytes calldata b) external payable returns (bytes memory) {
        emit Poked(msg.sender, msg.value, bump());
        return b;
    }
    function odd(uint8 mode, uint256 x) external returns (uint8) {
        bump();
        mode %= 8;
        if (mode == 5) { revert("odd"); }
        assembly {
            mstore(0, x)
            mstore(32, x)
            if iszero(mode) { mstore(0, and(x, 0xff)) return(0, 32) }
            if eq(mode, 1) { mstore(0, or(x, 0x100)) return(0, 32) }
            if eq(mode, 2) { return(0, 0) }
            if eq(mode, 3) { return(0, 31) }
            if eq(mode, 4) { mstore(0, and(x, 0xff)) return(0, 64) }
            if eq(mode, 6) { mstore(0, shl(224, 0x4e487b71)) mstore(4, x) revert(0, 36) }
            revert(0, mod(x, 33))
        }
    }
    function peek(uint256 x) external view returns (uint256 n, address who) {
        assembly { n := add(sload(0x9ee7), x) }
        who = msg.sender;
    }
    function poke(uint256 x) external {
        emit Poked(msg.sender, x, bump());
        if (x % 4 == 0) { revert(); }
    }
    function back(uint256 v, bytes calldata data) external payable returns (bool ok, bytes memory out) {
        bump();
        (ok, out) = msg.sender.call{value: v}(data);
        emit Poked(msg.sender, msg.value, bump());
    }
    function relay(bytes calldata data) external returns (bool ok, bytes memory out) {
        (ok, out) = msg.sender.call(data);
    }
}
"#;

type Word = [u8; 32];

fn number(word: &Word) -> BigUint {
    BigUint::from_bytes_be(word)
}

/// The low 256 bits.
fn low(n: BigUint) -> Word {
    to_word(&(n % (BigUint::from(1u8) << 256)))
}

/// `bytes` as the last value of a tuple whose heads so far are `heads`.
pub fn with_tail(heads: &[Word], bytes: &[u8]) -> Vec<u8> {
    let mut out = heads.concat();
    out.extend(to_word(&(32 * (heads.len() + 1)).into()));
    out.extend(to_word(&bytes.len().into()));
    out.extend(bytes);
    out.resize(out.len().next_multiple_of(32), 0);
    out
}

fn bump(host: &mut Host) -> Result<Word, Halt> {
    let slot = to_word(&0x9ee7u32.into());
    let n = low(number(&host.load(slot)) + 1u8);
    host.store(slot, n)?;
    Ok(n)
}

fn poked(host: &mut Host, value: Word, n: Word) -> Result<(), Halt> {
    let topic = keccak256(b"Poked(address,uint256,uint256)");
    let who = host.caller().word();
    host.log(vec![topic], [who, value, n].concat())
}

/// The arguments' words. The programs encode them strictly, so a `bytes` is the last tail.
struct Input(Vec<u8>);

impl Input {
    fn word(&self, i: usize) -> Word {
        self.0[32 * i..32 * (i + 1)].try_into().unwrap()
    }

    fn bytes(&self, i: usize) -> Vec<u8> {
        let at = usize::try_from(number(&self.word(i))).unwrap();
        let len = usize::try_from(number(&self.word(at / 32))).unwrap();
        self.0[at + 32..at + 32 + len].to_vec()
    }
}

pub fn native(host: &mut Host) -> Result<Vec<u8>, Halt> {
    let Some((selector, args)) = host.data().split_first_chunk::<4>() else {
        return if host.data().is_empty() { Ok(vec![]) } else { Err(Halt::revert([])) };
    };
    let is = |signature: &str| keccak256(signature.as_bytes())[..4] == selector[..];
    let known =
        ["echo(bytes)", "odd(uint8,uint256)", "peek(uint256)", "poke(uint256)", "back(uint256,bytes)", "relay(bytes)"];
    let Some(which) = known.iter().position(|signature| is(signature)) else { return Err(Halt::revert([])) };
    let input = Input(args.to_vec());
    let value = to_word(host.value());
    if !matches!(which, 0 | 4) && value != [0; 32] {
        return Err(Halt::revert([]));
    }
    match which {
        0 => {
            let n = bump(host)?;
            poked(host, value, n)?;
            Ok(with_tail(&[], &input.bytes(0)))
        }
        1 => odd(host, input.word(0)[31] % 8, input.word(1)),
        2 => {
            let n = low(number(&host.load(to_word(&0x9ee7u32.into()))) + number(&input.word(0)));
            Ok([n, host.caller().word()].concat())
        }
        3 => {
            let n = bump(host)?;
            poked(host, input.word(0), n)?;
            if input.word(0)[31].is_multiple_of(4) { Err(Halt::revert([])) } else { Ok(vec![]) }
        }
        4 => {
            bump(host)?;
            let (ok, out) = host.call(CallKind::Call, host.caller(), number(&input.word(0)), &input.bytes(1))?;
            let n = bump(host)?;
            poked(host, value, n)?;
            Ok(with_tail(&[to_word(&u8::from(ok).into())], &out))
        }
        _ => {
            let (ok, out) = host.call(CallKind::Call, host.caller(), BigUint::ZERO, &input.bytes(0))?;
            Ok(with_tail(&[to_word(&u8::from(ok).into())], &out))
        }
    }
}

fn odd(host: &mut Host, mode: u8, x: Word) -> Result<Vec<u8>, Halt> {
    bump(host)?;
    let mut byte = [0; 32];
    byte[31] = x[31];
    let mut wide = x;
    wide[30] |= 1;
    match mode {
        0 => Ok(byte.to_vec()),
        1 => Ok(wide.to_vec()),
        2 => Ok(vec![]),
        3 => Ok(x[..31].to_vec()),
        4 => Ok([byte, x].concat()),
        5 => Err(Halt::revert([&[0x08, 0xc3, 0x79, 0xa0], &with_tail(&[], b"odd")[..]].concat())),
        6 => Err(Halt::revert([&[0x4e, 0x48, 0x7b, 0x71], &x[..]].concat())),
        _ => {
            let len = usize::try_from(number(&x) % 33u8).unwrap();
            Err(Halt::revert(&x[..len]))
        }
    }
}

pub fn address() -> Address {
    Address::parse(ADDRESS).unwrap()
}

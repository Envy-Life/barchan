//! `ripemd160` and `ecrecover` for the interpreter's tests, plain and slow. `sha256` comes with the interpreter.

use num_bigint::BigUint;

use barchan::codegen::abi::keccak256;
use barchan::lang::interp::World;

/// Installs both at their addresses.
pub fn install(world: &mut World) {
    world.set_precompile(1, |input| Some(ecrecover(input)));
    world.set_precompile(3, |input| Some([&[0; 12], &ripemd160(input)[..]].concat()));
}

const ROUND: usize = 16;
#[rustfmt::skip]
const LEFT_WORD: [usize; 80] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
    3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
    1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
    4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
];
#[rustfmt::skip]
const RIGHT_WORD: [usize; 80] = [
    5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
    6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
    15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
    8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
    12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
];
#[rustfmt::skip]
const LEFT_TURN: [u32; 80] = [
    11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
    7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
    11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
    11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
    9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
];
#[rustfmt::skip]
const RIGHT_TURN: [u32; 80] = [
    8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
    9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
    9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
    15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
    8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
];
const LEFT_ADD: [u32; 5] = [0, 0x5a82_7999, 0x6ed9_eba1, 0x8f1b_bcdc, 0xa953_fd4e];
const RIGHT_ADD: [u32; 5] = [0x50a2_8be6, 0x5c4d_d124, 0x6d70_3ef3, 0x7a6d_76e9, 0];

fn mix(round: usize, x: u32, y: u32, z: u32) -> u32 {
    match round {
        0 => x ^ y ^ z,
        1 => (x & y) | (!x & z),
        2 => (x | !y) ^ z,
        3 => (x & z) | (y & !z),
        _ => x ^ (y | !z),
    }
}

pub fn ripemd160(data: &[u8]) -> [u8; 20] {
    let mut padded = data.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend((8 * data.len() as u64).to_le_bytes());
    let mut h: [u32; 5] = [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0];
    for block in padded.chunks(64) {
        let words: Vec<u32> = block.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
        let line = |word: &[usize; 80], turn: &[u32; 80], add: &[u32; 5], mirrored: bool| {
            let [mut a, mut b, mut c, mut d, mut e] = h;
            for i in 0..80 {
                let round = i / ROUND;
                let mixed = mix(if mirrored { 4 - round } else { round }, b, c, d);
                let sum = a.wrapping_add(mixed).wrapping_add(words[word[i]]).wrapping_add(add[round]);
                let next = sum.rotate_left(turn[i]).wrapping_add(e);
                (a, e, d, c, b) = (e, d, c.rotate_left(10), b, next);
            }
            [a, b, c, d, e]
        };
        let l = line(&LEFT_WORD, &LEFT_TURN, &LEFT_ADD, false);
        let r = line(&RIGHT_WORD, &RIGHT_TURN, &RIGHT_ADD, true);
        let sum = |i: usize| h[(i + 1) % 5].wrapping_add(l[(i + 2) % 5]).wrapping_add(r[(i + 3) % 5]);
        h = [sum(0), sum(1), sum(2), sum(3), sum(4)];
    }
    let mut out = [0; 20];
    for (to, word) in out.chunks_mut(4).zip(h) {
        to.copy_from_slice(&word.to_le_bytes());
    }
    out
}

fn big(digits: &str) -> BigUint {
    BigUint::parse_bytes(digits.as_bytes(), 16).unwrap()
}

/// A point of secp256k1, or `None` for the one at infinity.
type Point = Option<(BigUint, BigUint)>;

struct Curve {
    /// The field's prime.
    p: BigUint,
    /// The group's order, a prime too.
    n: BigUint,
    g: Point,
}

impl Curve {
    fn new() -> Curve {
        let x = big("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
        let y = big("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
        Curve {
            p: big("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f"),
            n: big("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141"),
            g: Some((x, y)),
        }
    }

    fn inverse(v: &BigUint, prime: &BigUint) -> BigUint {
        v.modpow(&(prime - 2u8), prime)
    }

    fn add(&self, a: &Point, b: &Point) -> Point {
        let (Some((x1, y1)), Some((x2, y2))) = (a, b) else { return a.clone().or_else(|| b.clone()) };
        let p = &self.p;
        let slope = if x1 != x2 {
            (p + y2 - y1) * Self::inverse(&((p + x2 - x1) % p), p) % p
        } else if y1 == y2 {
            3u8 * x1 * x1 * Self::inverse(&(2u8 * y1 % p), p) % p
        } else {
            return None;
        };
        let x = (&slope * &slope + 2u8 * p - x1 - x2) % p;
        let y = (slope * (p + x1 - &x) + p - y1) % p;
        Some((x, y))
    }

    fn times(&self, k: &BigUint, point: &Point) -> Point {
        let mut sum = None;
        for bit in (0..k.bits()).rev() {
            sum = self.add(&sum, &sum);
            if k.bit(bit) {
                sum = self.add(&sum, point);
            }
        }
        sum
    }
}

/// The signer's address as one word, or nothing when the signature is invalid.
pub fn ecrecover(input: &[u8]) -> Vec<u8> {
    let mut words = input.to_vec();
    words.resize(128, 0);
    let words: Vec<BigUint> = words.chunks(32).map(BigUint::from_bytes_be).collect();
    signer(&words[0], &words[1], &words[2], &words[3]).unwrap_or_default()
}

fn signer(hash: &BigUint, v: &BigUint, r: &BigUint, s: &BigUint) -> Option<Vec<u8>> {
    let curve = Curve::new();
    let (p, n) = (&curve.p, &curve.n);
    let zero = BigUint::ZERO;
    let odd = u8::try_from(v).ok().and_then(|v| v.checked_sub(27)).filter(|odd| *odd < 2)? == 1;
    if *r == zero || *s == zero || r >= n || s >= n {
        return None;
    }
    let square = (r * r % p * r + 7u8) % p;
    let mut y = square.modpow(&((p + 1u8) >> 2), p);
    if &y * &y % p != square {
        return None;
    }
    if y.bit(0) != odd {
        y = p - y;
    }
    // The key is (s·R − hash·G) / r.
    let inverse = Curve::inverse(r, n);
    let from_g = (n - hash % n) * &inverse % n;
    let from_r = s * &inverse % n;
    let (x, y) = curve.add(&curve.times(&from_g, &curve.g), &curve.times(&from_r, &Some((r.clone(), y))))?;
    let mut key = vec![];
    for half in [x, y] {
        let bytes = half.to_bytes_be();
        key.resize(key.len() + 32 - bytes.len(), 0);
        key.extend(bytes);
    }
    let mut word = keccak256(&key).to_vec();
    word[..12].fill(0);
    Some(word)
}

/// The vectors of the RIPEMD-160 paper, and the example of the precompiled contract at evm.codes.
#[test]
fn the_test_hashes_match_published_vectors() {
    for (text, hash) in [
        ("", "9c1185a5c5e9fc54612808977ee8f548b2258d31"),
        ("abc", "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"),
        ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "12a053384a9c0c88e405a06c27dcf49ada62eb2b"),
    ] {
        assert_eq!(hex::encode(ripemd160(text.as_bytes())), hash, "{text}");
    }
    let input = "456e9aea5e197a1f1af7a3e85a3212fa4049a3ba34c2289b4c860fc0b0c64ef3\
                 000000000000000000000000000000000000000000000000000000000000001c\
                 9242685bf161793cc25603c231bc2f568eb630ea16aa137d2664ac8038825608\
                 4f8ae3bd7535248d0bd448298cc2e2071e56992d0774dc340c368ae950852ada";
    let mut input = hex::decode(input).unwrap();
    let signer = "0000000000000000000000007156526fbd7a3c72969b54f64e42c10fbb768c8a";
    assert_eq!(hex::encode(ecrecover(&input)), signer);
    input[63] = 29;
    assert!(ecrecover(&input).is_empty(), "v is 27 or 28");
}

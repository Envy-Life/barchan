//! RFC 0010: an example's `VECTORS` file, the inputs on which its word endpoints are tested.
//!
//! A 256-bit input space cannot be enumerated, so the file lists inputs only; the `ORACLE` model computes
//! every expected value. Each line names an endpoint and is one of:
//!
//! ```text
//! <endpoint> <word>...                          one input, in canonical decimal
//! <endpoint> splitmix64 seed <n> count <k>      k inputs from the pinned generator below
//! <endpoint> boundary                           every combination of the limb boundary values
//! ```
//!
//! `boundary` takes each `u128` limb of each argument from {0, 1, 2¹²⁷, 2¹²⁸ − 1}, so an endpoint of `n` words
//! has `4^(2n)` inputs. The generator is SplitMix64, written out here so its stream never changes with a
//! dependency. Each argument is drawn as one of: a boundary word (0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1 or
//! 2²⁵⁶ − 1), a uniform word, or an earlier argument plus −1, 0 or +1 (so that amounts meet balances).

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

use crate::mir::export::decimal;

/// One endpoint's inputs, each a list of argument words.
pub type Inputs = Vec<Vec<BigUint>>;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Line {
    Fixed(Vec<BigUint>),
    Generated { seed: u64, count: usize },
    Boundary,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vectors {
    lines: Vec<(String, Line)>,
}

/// The most generated inputs one line may ask for.
const MAX_COUNT: usize = 1 << 16;

fn max_word() -> BigUint {
    (BigUint::from(1u8) << 256u32) - 1u8
}

impl Vectors {
    pub fn parse(text: &str) -> Result<Vectors> {
        let mut lines = vec![];
        for (i, line) in text.lines().enumerate() {
            let at = || format!("VECTORS line {}", i + 1);
            let words: Vec<&str> = line.split(' ').collect();
            let entry = match words.as_slice() {
                [name, "boundary"] => (name, Line::Boundary),
                [name, "splitmix64", "seed", seed, "count", count] => {
                    let count: usize = decimal(count).map_err(|e| anyhow!("{}: {e}", at()))?;
                    if count == 0 || count > MAX_COUNT {
                        bail!("{}: count {count} is not in 1..={MAX_COUNT}", at());
                    }
                    (name, Line::Generated { seed: decimal(seed).map_err(|e| anyhow!("{}: {e}", at()))?, count })
                }
                [name, values @ ..] if !values.is_empty() => {
                    let parse = |v: &&str| -> Result<BigUint> {
                        let n: BigUint =
                            canonical(v).ok_or_else(|| anyhow!("{}: `{v}` is not a canonical decimal", at()))?;
                        if n > max_word() {
                            bail!("{}: `{v}` does not fit in 256 bits", at());
                        }
                        Ok(n)
                    };
                    (name, Line::Fixed(values.iter().map(parse).collect::<Result<_>>()?))
                }
                _ => bail!(
                    "{}: expected `<endpoint> <word>...`, `<endpoint> splitmix64 seed <n> count <k>` or `<endpoint> boundary`, found `{line}`",
                    at()
                ),
            };
            lines.push(((*entry.0).to_owned(), entry.1));
        }
        Ok(Vectors { lines })
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.lines.iter().map(|(n, _)| n.as_str())
    }

    /// Every input for `endpoint`, in file order, checking that fixed inputs have `arity` words.
    pub fn expand(&self, endpoint: &str, arity: usize) -> Result<Inputs> {
        let mut out = vec![];
        for (name, line) in self.lines.iter().filter(|(n, _)| n == endpoint) {
            match line {
                Line::Fixed(words) if words.len() != arity => {
                    bail!("VECTORS: `{name}` takes {arity} words, but a line lists {}", words.len())
                }
                Line::Fixed(words) => out.push(words.clone()),
                Line::Generated { seed, count } => out.extend(generate(*seed, *count, arity)),
                Line::Boundary => out.extend(boundary(arity)),
            }
        }
        Ok(out)
    }
}

/// A canonical decimal: digits only, no leading zero.
fn canonical(s: &str) -> Option<BigUint> {
    let ok = !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s.len() == 1 || !s.starts_with('0'));
    ok.then(|| s.parse().ok()).flatten()
}

/// SPLITMIX64 (Steele, Lea and Flood, 2014).
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn word(&mut self) -> BigUint {
        (0..4).fold(BigUint::from(0u8), |acc, _| (acc << 64u32) + self.next())
    }
}

fn special_words() -> Vec<BigUint> {
    let w = BigUint::from(1u8) << 128u32;
    vec![BigUint::from(0u8), BigUint::from(1u8), &w - 1u8, w.clone(), w + 1u8, max_word()]
}

fn generate(seed: u64, count: usize, arity: usize) -> Inputs {
    let mut g = SplitMix64(seed);
    let specials = special_words();
    (0..count)
        .map(|_| {
            let mut args: Vec<BigUint> = vec![];
            for _ in 0..arity {
                let r = g.next();
                let v = match (r % 3, args.is_empty()) {
                    (0, _) | (2, true) => specials[((r >> 2) % specials.len() as u64) as usize].clone(),
                    (1, _) => g.word(),
                    _ => {
                        let base = &args[((r >> 2) % args.len() as u64) as usize];
                        match (r >> 8) % 3 {
                            0 if *base > BigUint::from(0u8) => base - 1u8,
                            1 if *base < max_word() => base + 1u8,
                            _ => base.clone(),
                        }
                    }
                };
                args.push(v);
            }
            args
        })
        .collect()
}

fn boundary(arity: usize) -> Inputs {
    let limbs = [0u128, 1, 1 << 127, u128::MAX];
    let n = 2 * arity;
    (0..4usize.pow(n as u32))
        .map(|mut code| {
            let picks: Vec<u128> = (0..n)
                .map(|_| {
                    let l = limbs[code % 4];
                    code /= 4;
                    l
                })
                .collect();
            picks.chunks(2).map(|c| BigUint::from(c[0]) + (BigUint::from(c[1]) << 128u32)).collect()
        })
        .collect()
}

/// A SHA-256 of the expanded inputs, printed with each run so a changed stream is visible.
pub fn digest(inputs: &Inputs) -> String {
    let mut h = Sha256::new();
    for args in inputs {
        for a in args {
            h.update(a.to_string().as_bytes());
            h.update(b" ");
        }
        h.update(b"\n");
    }
    hex::encode(h.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_generator_is_pinned() {
        // The first outputs of SplitMix64 from seed 0, as published with the algorithm.
        let mut g = SplitMix64(0);
        assert_eq!([g.next(), g.next()], [0xe220_a839_7b1d_cdaf, 0x6e78_9e6a_a1b9_65f4]);
        let a = generate(1, 64, 3);
        assert_eq!(a, generate(1, 64, 3));
        assert_ne!(a, generate(2, 64, 3));
        assert!(a.iter().flatten().all(|w| *w <= max_word()));
    }

    #[test]
    fn lines_expand_in_order() {
        let v = Vectors::parse("f 7 3 2\nf boundary\ng 1 2\nf splitmix64 seed 1 count 5\n").unwrap();
        let f = v.expand("f", 3).unwrap();
        assert_eq!(f.len(), 1 + 4096 + 5);
        assert_eq!(f[0], [7u8, 3, 2].map(BigUint::from));
        assert!(v.expand("g", 3).is_err(), "wrong arity");
        let w = BigUint::from(1u8) << 128u32;
        assert!(f.contains(&vec![w.clone(), BigUint::from(0u8), BigUint::from(1u8)]));
        assert!(f.contains(&vec![max_word(), max_word(), max_word()]));
    }

    #[test]
    fn malformed_lines_are_rejected() {
        let over = "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        for bad in
            ["f", "f 01", &format!("f {over}"), "f splitmix64 seed 1 count 0", "f splitmix64 seed x count 1", "f -1"]
        {
            assert!(Vectors::parse(bad).is_err(), "{bad}");
        }
    }
}

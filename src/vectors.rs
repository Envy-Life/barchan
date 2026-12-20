//! RFC 0010: an example's `VECTORS` file, the inputs on which its word endpoints are tested.
//!
//! A 256-bit input space cannot be enumerated, so the file lists inputs only; the `ORACLE` model computes
//! every expected value. Each line names an endpoint and is one of:
//!
//! ```text
//! <endpoint> <word>...                          one input, in canonical decimal
//! <endpoint> splitmix64 seed <n> count <k>      k inputs from the pinned generator below
//! <endpoint> boundary                           every combination of the limb boundary values
//! <endpoint> halves                             the same with the 64-bit half boundaries added (RFC 0017)
//! ```
//!
//! `boundary` takes each `u128` limb of each `uint256` argument from {0, 1, 2¹²⁷, 2¹²⁸ − 1}, so an endpoint of
//! `n` words has `4^(2n)` inputs. `halves` adds 2⁶⁴ − 1 and 2⁶⁴, where a limb product splits (RFC 0017), for
//! `6^(2n)` inputs. A narrower integer argument, such as a `uint64`, is one limb from {0, 1, 2^(w−1), 2^w − 1}
//! for its width `w`.
//!
//! The generator is SplitMix64, written out here so its stream never changes with a dependency. Each `uint256`
//! argument is drawn as one of: a boundary word (0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1 or 2²⁵⁶ − 1), a uniform word, or
//! an earlier argument plus −1, 0 or +1 (so that amounts meet balances). A narrower integer argument is drawn
//! as one of: a boundary value of its type or 2, a uniform value of its type, or a value below 16. A `bool` or
//! `address` argument is never drawn, so an endpoint that takes one lists fixed inputs only.
//!
//! A fixed input is any canonical word, even for a narrower argument: a value above its type is not a valid
//! encoding, so the model expects a revert.

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

use crate::codegen::abi::AbiType;
use crate::mir::export::decimal;
use crate::word::{from_limbs, max_word, parse_value};

/// One endpoint's inputs, each a list of argument words.
pub type Inputs = Vec<Vec<BigUint>>;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Line {
    Fixed(Vec<BigUint>),
    Generated { seed: u64, count: usize },
    Boundary,
    Halves,
}

/// A parsed `VECTORS` file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vectors {
    /// Each line's number, from 1, its endpoint and what it lists.
    lines: Vec<(usize, String, Line)>,
}

/// The most generated inputs one line may ask for.
const MAX_COUNT: usize = 1 << 16;

impl Vectors {
    /// Parses the file. Errors name the line.
    pub fn parse(text: &str) -> Result<Vectors> {
        let mut lines = vec![];
        for (i, line) in text.lines().enumerate() {
            let at = || format!("VECTORS line {}", i + 1);
            let words: Vec<&str> = line.split(' ').collect();
            let entry = match words.as_slice() {
                [name, "boundary"] => (name, Line::Boundary),
                [name, "halves"] => (name, Line::Halves),
                [name, "splitmix64", "seed", seed, "count", count] => {
                    let count: usize = decimal(count).map_err(|e| anyhow!("{}: {e}", at()))?;
                    if count == 0 || count > MAX_COUNT {
                        bail!("{}: count {count} is not in 1..={MAX_COUNT}", at());
                    }
                    (name, Line::Generated { seed: decimal(seed).map_err(|e| anyhow!("{}: {e}", at()))?, count })
                }
                [name, values @ ..] if !values.is_empty() => {
                    let parse = |v: &&str| parse_value(v, AbiType::Uint256).map_err(|e| anyhow!("{}: {e}", at()));
                    (name, Line::Fixed(values.iter().map(parse).collect::<Result<_>>()?))
                }
                _ => bail!(
                    "{}: expected `<endpoint> <word>...`, `<endpoint> splitmix64 seed <n> count <k>`, `<endpoint> boundary` or `<endpoint> halves`, found `{line}`",
                    at()
                ),
            };
            lines.push((i + 1, (*entry.0).to_owned(), entry.1));
        }
        Ok(Vectors { lines })
    }

    /// The endpoint each line names, in file order.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.lines.iter().map(|(_, n, _)| n.as_str())
    }

    /// Every input for `endpoint`, whose arguments have the ABI types `types`, in file order, checking that
    /// fixed inputs have one word per argument.
    pub fn expand(&self, endpoint: &str, types: &[AbiType]) -> Result<Inputs> {
        let arity = types.len();
        let mut out = vec![];
        for (number, name, line) in self.lines.iter().filter(|(_, n, _)| n == endpoint) {
            let drawn = !matches!(line, Line::Fixed(_));
            if drawn && let Some(ty) = types.iter().find(|t| matches!(t, AbiType::Bool | AbiType::Address)) {
                bail!("VECTORS line {number}: `{name}` takes a {}, which only fixed inputs may give", ty.abi_name());
            }
            match line {
                Line::Fixed(words) if words.len() != arity => {
                    bail!("VECTORS line {number}: `{name}` takes {arity} words, but the line lists {}", words.len())
                }
                Line::Fixed(words) => out.push(words.clone()),
                Line::Generated { seed, count } => out.extend(generate(*seed, *count, types)),
                Line::Boundary => out.extend(combinations(types, &[0, 1, 1 << 127, u128::MAX])),
                Line::Halves => out.extend(combinations(types, &[0, 1, HALF - 1, HALF, 1 << 127, u128::MAX])),
            }
        }
        Ok(out)
    }
}

/// SPLITMIX64 (Steele, Lea and Flood, 2014). The token histories (RFC 0007) draw from the same pinned stream.
pub(crate) struct SplitMix64(pub(crate) u64);

impl SplitMix64 {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn word(&mut self) -> BigUint {
        (0..4).fold(BigUint::from(0u8), |acc, _| (acc << 64u32) + self.next())
    }
}

fn special_words() -> Vec<BigUint> {
    let w = BigUint::from(1u8) << 128u32;
    vec![BigUint::from(0u8), BigUint::from(1u8), &w - 1u8, w.clone(), w + 1u8, max_word()]
}

/// 2⁶⁴, where a `u128` limb splits into halves.
const HALF: u128 = 1 << 64;

fn generate(seed: u64, count: usize, types: &[AbiType]) -> Inputs {
    let mut g = SplitMix64(seed);
    let specials = special_words();
    (0..count)
        .map(|_| {
            let mut args: Vec<BigUint> = vec![];
            for ty in types {
                let r = g.next();
                let v = match ty {
                    AbiType::Int(t) => {
                        let max = t.max_unsigned();
                        let narrow = [0, 1, 2, max / 2 + 1, max];
                        BigUint::from(match r % 3 {
                            0 => narrow[((r >> 2) % narrow.len() as u64) as usize],
                            1 => u128::from(g.next()) & max,
                            _ => u128::from((r >> 2) % 16),
                        })
                    }
                    AbiType::Uint256 => match (r % 3, args.is_empty()) {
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
                    },
                    AbiType::Bool | AbiType::Address => unreachable!("expand draws only integers"),
                };
                args.push(v);
            }
            args
        })
        .collect()
}

/// Every combination of limb values: each `uint256` argument's two limbs from `word_limbs`, each narrower
/// integer argument from its type's boundary values. The first limb varies fastest.
fn combinations(types: &[AbiType], word_limbs: &[u128]) -> Inputs {
    let choices: Vec<Vec<u128>> = types
        .iter()
        .flat_map(|ty| match ty {
            AbiType::Int(t) => {
                let max = t.max_unsigned();
                vec![vec![0, 1, max / 2 + 1, max]]
            }
            AbiType::Uint256 => vec![word_limbs.to_vec(), word_limbs.to_vec()],
            AbiType::Bool | AbiType::Address => unreachable!("expand draws only integers"),
        })
        .collect();
    let total: usize = choices.iter().map(Vec::len).product();
    (0..total)
        .map(|mut code| {
            let picks: Vec<u128> = choices
                .iter()
                .map(|c| {
                    let l = c[code % c.len()];
                    code /= c.len();
                    l
                })
                .collect();
            let mut at = 0;
            types
                .iter()
                .map(|ty| match ty {
                    AbiType::Int(_) => {
                        at += 1;
                        BigUint::from(picks[at - 1])
                    }
                    AbiType::Uint256 => {
                        at += 2;
                        from_limbs(picks[at - 2], picks[at - 1])
                    }
                    AbiType::Bool | AbiType::Address => unreachable!("expand draws only integers"),
                })
                .collect()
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
        let words = [AbiType::Uint256; 3];
        let a = generate(1, 64, &words);
        assert_eq!(a, generate(1, 64, &words));
        assert_ne!(a, generate(2, 64, &words));
        assert!(a.iter().flatten().all(|w| *w <= max_word()));
    }

    #[test]
    fn lines_expand_in_order() {
        let v = Vectors::parse("f 7 3 2\nf boundary\ng 1 2\nf splitmix64 seed 1 count 5\n").unwrap();
        let f = v.expand("f", &[AbiType::Uint256; 3]).unwrap();
        assert_eq!(f.len(), 1 + 4096 + 5);
        assert_eq!(f[0], [7u8, 3, 2].map(BigUint::from));
        let err = v.expand("g", &[AbiType::Uint256; 3]).unwrap_err().to_string();
        assert!(err.contains("VECTORS line 3: `g` takes 3 words, but the line lists 2"), "{err}");
        let w = BigUint::from(1u8) << 128u32;
        assert!(f.contains(&vec![w.clone(), BigUint::from(0u8), BigUint::from(1u8)]));
        assert!(f.contains(&vec![max_word(), max_word(), max_word()]));
    }

    #[test]
    fn narrow_arguments_stay_in_their_type() {
        use crate::mir::ir::IntTy;
        let types = [AbiType::Int(IntTy::U64), AbiType::Uint256];
        let v =
            Vectors::parse("d halves\nd boundary\nd splitmix64 seed 3 count 256\nd 18446744073709551616 7\n").unwrap();
        let inputs = v.expand("d", &types).unwrap();
        assert_eq!(inputs.len(), 4 * 36 + 4 * 16 + 256 + 1);
        let max64 = BigUint::from(u64::MAX);
        assert!(inputs[..inputs.len() - 1].iter().all(|args| args[0] <= max64));
        assert!(inputs.iter().any(|args| args[1] == BigUint::from(1u128 << 64)));
        assert!(inputs.iter().any(|args| args[0] == BigUint::from(0u8)));
        assert!(inputs.iter().any(|args| args[0] == BigUint::from(1u8)));
        // A fixed row may hold an invalid encoding, which the model expects to revert.
        assert_eq!(inputs.last().unwrap()[0], BigUint::from(1u128 << 64));
    }

    #[test]
    fn only_fixed_inputs_give_a_bool_or_an_address() {
        let v = Vectors::parse("f 1 2\nf boundary\n").unwrap();
        for ty in [AbiType::Bool, AbiType::Address] {
            let err = v.expand("f", &[ty, AbiType::Uint256]).unwrap_err().to_string();
            assert!(err.contains("VECTORS line 2: `f` takes a "), "{err}");
            let fixed = Vectors::parse("f 1 2\n").unwrap();
            assert_eq!(fixed.expand("f", &[ty, AbiType::Uint256]).unwrap().len(), 1);
        }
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

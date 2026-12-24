//! RFC 0034: storage, the ABI, arrays in memory and events, compared with Solidity.
//!
//! Each script runs on one node with four contracts: a Barchan program and the Solidity contract that says the same, each
//! under both profiles. Every reply, revert, log and stored word must be the same to the byte. The slots to compare are
//! those that either contract wrote, and `slots` checks some at addresses worked out here by hand.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::Path;

use num_bigint::BigUint;

use barchan::codegen::abi::{keccak256, selector};
use barchan::lang::yul;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::{self, Profile};
use barchan::word::to_word;

use crate::common::tools;
use crate::lang_common::{Rng, abi_tuple, checked, compile_solidity, install, panic_data, parallel, seeded, show};
use crate::{big, int};

#[path = "data/codec.rs"]
mod codec;
#[path = "data/storage.rs"]
mod storage;
#[path = "data/values.rs"]
mod values;

/// An ABI value.
#[derive(Debug, Clone, PartialEq)]
pub enum V {
    /// A word.
    W([u8; 32]),
    /// A `bytes` or `string`.
    B(Vec<u8>),
    /// A dynamic array.
    L(Vec<V>),
    /// A fixed array or a struct.
    T(Vec<V>),
    /// An array that has no elements to tell whether it is dynamic is never made, except this one.
    Empty,
}

pub fn n(n: usize) -> V {
    V::W(to_word(&big(n)))
}

/// A signed number.
pub fn i(v: i64) -> V {
    V::W(to_word(&int(v)))
}

pub fn b(bytes: impl AsRef<[u8]>) -> V {
    V::B(bytes.as_ref().to_vec())
}

/// A `bytesN`.
pub fn left(bytes: &[u8]) -> V {
    let mut word = [0; 32];
    word[..bytes.len()].copy_from_slice(bytes);
    V::W(word)
}

impl V {
    fn dynamic(&self) -> bool {
        match self {
            V::W(_) => false,
            V::B(_) | V::L(_) | V::Empty => true,
            V::T(parts) => parts.iter().any(V::dynamic),
        }
    }

    fn encoded(&self) -> Vec<u8> {
        match self {
            V::W(word) => word.to_vec(),
            V::B(bytes) => {
                let mut out = [to_word(&big(bytes.len())).as_slice(), bytes].concat();
                out.resize(out.len().next_multiple_of(32), 0);
                out
            }
            V::L(parts) => [to_word(&big(parts.len())).to_vec(), tuple(parts)].concat(),
            V::Empty => vec![0; 32],
            V::T(parts) => tuple(parts),
        }
    }
}

/// The strict encoding of a tuple, by the ABI specification.
pub fn tuple(parts: &[V]) -> Vec<u8> {
    let parts: Vec<_> = parts.iter().map(|part| (part.dynamic(), part.encoded())).collect();
    abi_tuple(&parts)
}

/// A type, for signatures and random values.
#[derive(Debug, Clone)]
pub enum T {
    /// The ABI name and the values: a random word of the type.
    Word(String),
    /// An index, most often in range, spelled `i`.
    Index,
    /// An enum of three variants, spelled `k`.
    Kind,
    /// One of few addresses, spelled `w`, so that calls meet the same entries again.
    Who,
    Bytes(String),
    List(Box<T>),
    Fixed(Box<T>, usize),
    Tuple(Vec<T>),
}

impl T {
    /// Reads types as the ABI spells them, with the names above.
    pub fn list(text: &str) -> Vec<T> {
        let mut rest = text;
        let mut out = vec![];
        while !rest.is_empty() {
            out.push(T::read(&mut rest));
            rest = rest.strip_prefix(',').unwrap_or(rest);
        }
        out
    }

    fn read(rest: &mut &str) -> T {
        let mut ty = if let Some(inside) = rest.strip_prefix('(') {
            *rest = inside;
            let mut parts = vec![];
            while !rest.starts_with(')') {
                parts.push(T::read(rest));
                *rest = rest.strip_prefix(',').unwrap_or(rest);
            }
            *rest = &rest[1..];
            T::Tuple(parts)
        } else {
            let end = rest.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(rest.len());
            let name = &rest[..end];
            *rest = &rest[end..];
            match name {
                "i" => T::Index,
                "k" => T::Kind,
                "w" => T::Who,
                "bytes" | "string" => T::Bytes(name.to_owned()),
                _ => T::Word(name.to_owned()),
            }
        };
        while let Some(inside) = rest.strip_prefix('[') {
            let end = inside.find(']').unwrap();
            ty = match inside[..end].parse() {
                Ok(len) => T::Fixed(Box::new(ty), len),
                Err(_) => T::List(Box::new(ty)),
            };
            *rest = &inside[end + 1..];
        }
        ty
    }

    fn name(&self) -> String {
        match self {
            T::Word(name) | T::Bytes(name) => name.clone(),
            T::Index => "uint256".to_owned(),
            T::Kind => "uint8".to_owned(),
            T::Who => "address".to_owned(),
            T::List(t) => format!("{}[]", t.name()),
            T::Fixed(t, len) => format!("{}[{len}]", t.name()),
            T::Tuple(ts) => format!("({})", ts.iter().map(T::name).collect::<Vec<_>>().join(",")),
        }
    }

    pub fn random(&self, rng: &mut Rng) -> V {
        match self {
            T::Index => n(rng.below(5)),
            T::Kind => n(rng.below(3)),
            T::Who => n(0x1000 + rng.below(3)),
            T::Bytes(_) => {
                let len = *rng.pick(&[0, 1, 5, 30, 31, 32, 33, 63, 64, 65, 100]);
                V::B((0..len).map(|_| if rng.below(8) == 0 { 0 } else { rng.next() as u8 }).collect())
            }
            T::List(t) => {
                let len = *rng.pick(&[0, 1, 2, 3, 5, 17, 33]);
                let len = if matches!(**t, T::Word(_) | T::Index | T::Kind | T::Who) { len } else { len % 4 };
                if len == 0 { V::Empty } else { V::L((0..len).map(|_| t.random(rng)).collect()) }
            }
            T::Fixed(t, len) => V::T((0..*len).map(|_| t.random(rng)).collect()),
            T::Tuple(ts) => V::T(ts.iter().map(|t| t.random(rng)).collect()),
            T::Word(name) => {
                let digits = name.trim_start_matches(|c: char| c.is_ascii_alphabetic());
                let size: usize = digits.parse().unwrap_or(0);
                match name.trim_end_matches(|c: char| c.is_ascii_digit()) {
                    "bool" => n(rng.below(2)),
                    "address" => V::W(to_word(&rng.bits(160))),
                    "bytes" => left(
                        &rng.bits(8 * size).to_bytes_be().iter().copied().chain([0; 32]).take(size).collect::<Vec<_>>(),
                    ),
                    "uint" => V::W(to_word(&match rng.below(4) {
                        0 => big(rng.below(9) % (1 << size.min(8))),
                        1 => (BigUint::from(1u8) << size) - 1u8,
                        _ => rng.bits(size),
                    })),
                    "int" => {
                        let half = BigUint::from(1u8) << (size - 1);
                        let low = match rng.below(4) {
                            0 => half.clone(),
                            1 => half.clone() - 1u8,
                            _ => rng.bits(size),
                        };
                        let negative = low >= half;
                        let above = (BigUint::from(1u8) << 256) - (BigUint::from(1u8) << size);
                        V::W(to_word(&if negative { low + above } else { low }))
                    }
                    other => panic!("no such type: {other}"),
                }
            }
        }
    }
}

/// Function `call`, such as `set(uint8,(k,i)[])`: its calldata with these arguments.
pub fn calldata(call: &str, args: &[V]) -> Vec<u8> {
    let (name, types) = call.split_once('(').unwrap();
    let types = T::list(&types[..types.len() - 1]);
    assert_eq!(types.len(), args.len(), "{call}");
    let types: Vec<String> = types.iter().map(T::name).collect();
    [selector(&format!("{name}({})", types.join(","))).as_slice(), &tuple(args)].concat()
}

/// `call` with random arguments.
pub fn random_call(call: &str, rng: &mut Rng) -> Vec<u8> {
    let types = call.split_once('(').unwrap().1;
    let args: Vec<V> = T::list(&types[..types.len() - 1]).iter().map(|t| t.random(rng)).collect();
    calldata(call, &args)
}

/// The same contract four times.
pub struct Twins {
    pub node: Node,
    /// What each is, and its address. Solidity's come first.
    pub at: Vec<(String, String)>,
    /// Every slot that one of them wrote.
    written: RefCell<BTreeSet<[u8; 32]>>,
}

pub fn file(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lang_yul/data").join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The program's object and its Yul for the default profile, which solc's optimizer takes too.
pub fn yul_of(source: &str) -> (String, String) {
    yul_for(source, Profile::Default)
}

/// The program's object and its Yul for `profile`.
pub fn yul_for(source: &str, profile: Profile) -> (String, String) {
    let program = checked(source).unwrap_or_else(|e| panic!("{e}"));
    (yul::object(&program), yul::generate(&program, None, profile).unwrap())
}

/// The topics and the data of a log.
pub type Log = (Vec<[u8; 32]>, Vec<u8>);

/// The longest runtime that a transaction can create (EIP-170).
const MAX_CODE: usize = 24_576;

impl Twins {
    /// Deploys the program and the contract `name`, each with `args` after its creation code.
    pub fn new(barchan: &str, solidity: &str, name: &str, args: &[V]) -> Twins {
        Twins::built(|profile| yul_for(barchan, profile), solidity, name, args)
    }

    /// The same Yul under both profiles.
    pub fn of_yul(object: &str, yul: &str, solidity: &str, name: &str, args: &[V]) -> Twins {
        Twins::built(|_| (object.to_owned(), yul.to_owned()), solidity, name, args)
    }

    fn built(yul: impl Fn(Profile) -> (String, String) + Sync, solidity: &str, name: &str, args: &[V]) -> Twins {
        let solc = tools().0;
        let creations = parallel(4, |i| {
            let profile = Profile::ALL[i % 2];
            let built = if i < 2 {
                let files = [("a.sol".to_owned(), solidity.to_owned())];
                compile_solidity(&solc, &files, &[("a.sol", name)], profile).map(|mut all| all.remove(0))
            } else {
                let (object, yul) = yul(profile);
                solc::compile(&solc, "program.yul", &object, &yul, profile).map_err(|e| format!("{e:#}"))
            };
            let language = if i < 2 { "Solidity" } else { "Barchan" };
            let built = built.unwrap_or_else(|e| panic!("{name}, {language}, {profile}: {e}"));
            (format!("{language} {profile}"), [built.creation, tuple(args)].concat(), built.runtime)
        });
        let mut node = Node::start(&tools().1).unwrap();
        node.set_call_gas(25_000_000);
        let large = creations.iter().any(|(_, _, runtime)| runtime.len() > MAX_CODE);
        assert!(!large || args.is_empty(), "{name} is too large to deploy, and its constructor would not run");
        let place = |(i, (what, creation, runtime)): (usize, (String, Vec<u8>, Vec<u8>))| {
            (what, if large { install(&node, i, &runtime) } else { node.deploy(&creation).unwrap().0 })
        };
        let at = creations.into_iter().enumerate().map(place).collect();
        Twins { node, at, written: RefCell::default() }
    }

    fn agree<R: PartialEq>(&self, what: &str, of: impl Fn(&str) -> R, text: impl Fn(&R) -> String) -> R {
        let mut all = self.at.iter().map(|(name, at)| (name, of(at)));
        let (first, want) = all.next().unwrap();
        for (name, got) in all {
            assert!(got == want, "{what}\n{first}: {}\n{name}: {}", text(&want), text(&got));
        }
        want
    }

    /// Solidity's reply to a call and Barchan's. The profiles of each must agree.
    pub fn both(&self, what: &str, data: &[u8]) -> [Outcome; 2] {
        ["Solidity", "Barchan"].map(|language| {
            let at = self.at.iter().filter(|(name, _)| name.starts_with(language));
            let call = |(name, at): &(String, String)| {
                self.node.call(at, data, 0).unwrap_or_else(|e| panic!("{what}: {name}: {e:#}"))
            };
            let mut replies = at.map(call);
            let first = replies.next().unwrap();
            assert!(replies.all(|r| r == first), "{what}: the profiles of {language} differ");
            first
        })
    }

    /// Barchan's reply to a call to which Solidity replies differently.
    pub fn ours(&self, signature: &str, args: &[V]) -> Outcome {
        let ours = self.at.iter().filter(|(what, _)| what.starts_with("Barchan"));
        let mut replies = ours.map(|(_, at)| self.node.call(at, &calldata(signature, args), 0).unwrap());
        let first = replies.next().unwrap();
        assert!(replies.all(|r| r == first), "{signature}: the profiles differ");
        first
    }

    /// Runs a transaction on each. The reply, the logs and every written slot must agree. Returns the reply and the logs.
    pub fn send(&self, what: &str, data: &[u8]) -> (Outcome, Vec<Log>) {
        let outcome = self.agree(what, |at| self.node.call(at, data, 0).unwrap(), show);
        let logs = self.agree(
            what,
            |at| {
                let mined = self.node.transact(at, data, 0).unwrap();
                assert_eq!(mined.success, matches!(outcome, Outcome::Returned(_)), "{what}");
                let stores = self.node.trace(&mined.hash).unwrap().stores;
                self.written.borrow_mut().extend(stores.iter().map(|s| s.slot));
                mined.logs.into_iter().map(|l| (l.topics, l.data)).collect::<Vec<_>>()
            },
            |logs| format!("{logs:02x?}"),
        );
        self.compare_slots(what);
        (outcome, logs)
    }

    fn compare_slots(&self, what: &str) {
        for slot in self.written.borrow().iter() {
            self.agree(
                &format!("{what}\nslot 0x{}", hex::encode(slot)),
                |at| self.node.storage_word(at, slot).unwrap(),
                |word| hex::encode(word),
            );
        }
    }

    /// A transaction that must succeed.
    pub fn good(&self, call: &str, args: &[V]) -> Vec<u8> {
        match self.send(call, &calldata(call, args)).0 {
            Outcome::Returned(data) => data,
            other => panic!("{call}: {}", show(&other)),
        }
    }

    /// A transaction that must revert with `data`.
    pub fn bad(&self, call: &str, args: &[V], data: &[u8]) {
        let got = self.send(call, &calldata(call, args)).0;
        assert!(got == Outcome::Reverted(data.to_vec()), "{call}: {}", show(&got));
    }

    pub fn panics(&self, call: &str, args: &[V], code: u8) {
        self.bad(call, args, &panic_data(code));
    }

    /// The word at a slot, which all must have.
    pub fn slot(&self, slot: &BigUint) -> [u8; 32] {
        let slot = to_word(slot);
        self.agree(
            &format!("slot 0x{}", hex::encode(slot)),
            |at| self.node.storage_word(at, &slot).unwrap(),
            |word| hex::encode(word),
        )
    }

    /// Stores a word at a slot of each.
    pub fn poke(&self, slot: &BigUint, word: [u8; 32]) {
        for (_, at) in &self.at {
            self.node.set_storage_word(at, &to_word(slot), word).unwrap();
        }
    }
}

/// `keccak256(parts…)` as a slot.
pub fn hash(parts: &[&[u8]]) -> BigUint {
    BigUint::from_bytes_be(&keccak256(&parts.concat()))
}

/// Where the data of the array or string at `slot` starts.
pub fn data(slot: &BigUint) -> BigUint {
    hash(&[&to_word(slot)])
}

/// What is wrong, the Yul with it, and calls that show it.
pub type Mutant = (&'static str, String, Box<dyn Fn(&Twins) + Sync>);

pub fn edited(yul: &str, from: &str, to: &str) -> String {
    assert!(yul.contains(from), "no `{from}` in\n{yul}");
    yul.replace(from, to)
}

/// Every mutant of the program in `{name}.barchan` fails its calls, which pass on the program as it is.
pub fn all_caught(name: &str, contract: &str, mutants: Vec<Mutant>) {
    let (object, yul) = yul_of(&file(&format!("{name}.barchan")));
    let solidity = file(&format!("{name}.sol"));
    let twins = Twins::of_yul(&object, &yul, &solidity, contract, &[]);
    mutants.iter().for_each(|(_, _, script)| script(&twins));
    let caught = parallel(mutants.len(), |i| {
        let (what, yul, script) = &mutants[i];
        let twins = Twins::of_yul(&object, yul, &solidity, contract, &[]);
        let run = std::panic::AssertUnwindSafe(|| script(&twins));
        (*what, std::panic::catch_unwind(run).is_err())
    });
    assert!(caught.iter().all(|(_, failed)| *failed), "{caught:?}");
}

//! RFC 0030: random programs run by the interpreter and by the compiled bytecode on Anvil.
//!
//! The ignored tests need the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`). One calls every operator
//! on the boundary values of 14 integer types. The other generates programs. It compiles each program
//! under both solc profiles and sends every call to both deployments as a transaction. Return or revert bytes, logs and
//! the slots written must equal the interpreter's. `LANG_DIFF_SEED` and `LANG_DIFF_COUNT` choose the programs.

mod common;
#[path = "lang_diff/generate.rs"]
mod generate;
#[path = "common/lang.rs"]
mod lang_common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::interp::{Machine, Outcome, Storage, Word};
use barchan::lang::ir::{Program, Ty};
use barchan::lang::yul;
use barchan::tools::anvil::{self, Mined, Node};
use barchan::tools::solc::{self, Profile};
use barchan::word::to_word;

use generate::{Generated, SHAPES, argument, program, spell};
use lang_common::{Rng, checked, parallel};

const ENTRIES: usize = 8;
const CALLS: usize = 6;
/// The interpreter's steps for one call. The generated loops need far fewer.
const FUEL: u64 = 200_000;
/// The longest code of a contract, in bytes (EIP-170).
const MAX_CODE: usize = 24_576;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |text| text.parse().unwrap_or_else(|_| panic!("{name} is a decimal u64")))
}

/// What the calls of one program did, so that a run which only ever reverts is visible.
#[derive(Default, Debug)]
struct Tally {
    returned: usize,
    rejected: usize,
    panicked: BTreeMap<u8, usize>,
    logs: usize,
    writes: usize,
    out_of_gas: usize,
    /// Deployments whose constructor rejected every try, so that no call ran.
    never_created: usize,
    /// Builds whose code is longer than the EVM lets a contract be.
    too_long: usize,
}

impl Tally {
    fn count(&mut self, outcome: &Outcome) {
        match outcome {
            Outcome::Returned { logs, writes, .. } => {
                self.returned += 1;
                self.logs += logs.len();
                self.writes += writes.len();
            }
            Outcome::Reverted { data } => match data.last() {
                Some(code) => *self.panicked.entry(*code).or_default() += 1,
                None => self.rejected += 1,
            },
        }
    }

    fn add(&mut self, other: Tally) {
        self.returned += other.returned;
        self.rejected += other.rejected;
        self.logs += other.logs;
        self.writes += other.writes;
        self.out_of_gas += other.out_of_gas;
        self.never_created += other.never_created;
        self.too_long += other.too_long;
        for (code, n) in other.panicked {
            *self.panicked.entry(code).or_default() += n;
        }
    }
}

/// The observable result of one call: its bytes, its logs and the final value of every slot it wrote.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    success: bool,
    data: String,
    logs: Vec<(Vec<String>, String)>,
    slots: Vec<(String, String)>,
}

/// The final value of every slot in `slots`: the last write, or else the value before the call.
fn finals(writes: &[(Word, Word)], before: &Storage, slots: &BTreeSet<Word>) -> Vec<(String, String)> {
    let last: BTreeMap<&Word, &Word> = writes.iter().map(|(slot, value)| (slot, value)).collect();
    let value = |slot: &Word| last.get(slot).map_or_else(|| before.get(slot).copied().unwrap_or_default(), |v| **v);
    slots.iter().map(|slot| (hex::encode(slot), hex::encode(value(slot)))).collect()
}

/// The arguments' words, now and then noncanonical.
fn arguments(rng: &mut Rng, params: &[Ty]) -> Vec<BigUint> {
    params.iter().map(|ty| if rng.below(60) == 0 { rng.bits(256) } else { argument(rng, ty) }).collect()
}

/// Compares one transaction. `writes` and `logs` of a reverted one count as none.
fn difference(node: &Node, mined: &Mined, outcome: &Outcome, before: &Storage) -> Result<(), String> {
    let trace = node.trace(&mined.hash).map_err(|e| format!("{e:#}"))?;
    let stores: Vec<(Word, Word)> = trace.committed.iter().map(|c| (c.store.slot, c.store.value)).collect();
    let (success, bytes, logs, writes) = match outcome {
        Outcome::Returned { data, logs, writes } => (true, data, &logs[..], &writes[..]),
        Outcome::Reverted { data } => (false, data, &[][..], &[][..]),
    };
    let slots: BTreeSet<Word> = writes.iter().chain(&stores).map(|(slot, _)| *slot).collect();
    let show = |topics: &[Word], data: &[u8]| (topics.iter().map(hex::encode).collect(), hex::encode(data));
    let ours = Seen {
        success,
        data: hex::encode(bytes),
        logs: logs.iter().map(|l| show(&l.topics, &l.data)).collect(),
        slots: finals(writes, before, &slots),
    };
    let theirs = Seen {
        success: mined.success,
        data: hex::encode(&trace.output),
        logs: mined.logs.iter().map(|l| show(&l.topics, &l.data)).collect(),
        slots: finals(&stores, before, &slots),
    };
    if ours == theirs { Ok(()) } else { Err(format!("\ninterpreter {ours:#?}\nbytecode {theirs:#?}")) }
}

/// Creates the contract with constructor arguments that succeed, if a few tries find some.
fn create<'p>(
    node: &Node,
    program: &'p Program,
    creation: &[u8],
    tries: &[Vec<BigUint>],
    tally: &mut Tally,
) -> Result<Option<(String, Machine<'p>)>, String> {
    let machine = |address| {
        let mut machine = Machine::new(program, None, address).map_err(|e| format!("{e:#}"))?;
        machine.fuel = FUEL;
        Ok::<_, String>(machine)
    };
    for args in tries {
        let mut code = creation.to_vec();
        args.iter().for_each(|arg| code.extend(to_word(arg)));
        let created = node.create_from(&node.default_sender(), &code, 0).map_err(|e| format!("{e:#}"))?;
        let address =
            created.address.as_deref().map_or(Ok(Address::ZERO), Address::parse).map_err(|e| e.to_string())?;
        let mut machine = machine(address)?;
        let outcome = machine.construct(node.default_sender(), args).map_err(|e| e.to_string())?;
        // A creation returns its code, so only revert data is comparable.
        let returned = matches!(outcome, Outcome::Returned { .. });
        let outcome = match outcome {
            Outcome::Returned { logs, writes, .. } => Outcome::Returned { data: created.code.clone(), logs, writes },
            reverted => reverted,
        };
        difference(node, &created.mined, &outcome, &Storage::new())
            .map_err(|e| format!("constructor with {args:?}: {e}"))?;
        tally.count(&outcome);
        if returned {
            let at = created.address.expect("a creation that returned has an address");
            return Ok(Some((at, machine)));
        }
    }
    Ok(None)
}

/// Runs one program both ways. `Err` explains the first difference.
fn compare(solc: &Path, node: &Node, made: &Generated, rng: &mut Rng) -> Result<Tally, String> {
    let program = checked(&made.source)?;
    let yul = yul::generate(&program, None).map_err(|e| format!("generate: {e:#}"))?;
    let mut tally = Tally::default();
    let tries: Vec<Vec<BigUint>> = (0..6).map(|_| arguments(rng, &made.constructor)).collect();
    let mut deployed = vec![];
    for profile in Profile::ALL {
        let compiled = solc::compile(solc, "Fuzz.yul", &yul::object(&program), &yul, profile)
            .map_err(|e| format!("solc ({}): {e:#}", profile.name()))?;
        if compiled.runtime.len() > MAX_CODE {
            tally.too_long += 1;
            continue;
        }
        let made = create(node, &program, &compiled.creation, &tries, &mut tally)
            .map_err(|e| format!("({}) {e}", profile.name()))?;
        match made {
            Some((at, machine)) => deployed.push((profile, at, machine)),
            None => tally.never_created += 1,
        }
    }
    for call in 0..ENTRIES * CALLS {
        let entry = &made.entries[call % ENTRIES];
        let listed = program.entries.iter().find(|e| e.name == entry.name).expect("every entry is listed");
        let mut data = keccak256(program.signature(listed).as_bytes())[..4].to_vec();
        arguments(rng, &entry.params).iter().for_each(|arg| data.extend(to_word(arg)));
        match rng.below(40) {
            0 => drop(data.pop()),
            1 => data.push(1),
            _ => {}
        }
        for (profile, at, machine) in &mut deployed {
            let what = |e: String| format!("{} with 0x{} ({}): {e}", entry.name, hex::encode(&data), profile.name());
            let before = machine.clone();
            let outcome = machine.call(node.default_sender(), &data).map_err(|e| what(e.to_string()))?;
            let mined = match node.transact(at, &data, 0) {
                Ok(mined) => mined,
                Err(e) if format!("{e:#}").contains("out-of-gas") => {
                    *machine = before;
                    tally.out_of_gas += 1;
                    continue;
                }
                Err(e) => return Err(what(format!("{e:#}"))),
            };
            difference(node, &mined, &outcome, before.storage()).map_err(what)?;
            tally.count(&outcome);
        }
    }
    Ok(tally)
}

/// Each program has its own generator, so one can be replayed without the others.
fn rng_of(seed: u64, index: usize) -> Rng {
    Rng::seeded(seed.wrapping_mul(1_000_003).wrapping_add(index as u64))
}

#[test]
fn random_programs_check() {
    let results = parallel(200, |i| {
        let made = program(&mut rng_of(7, i), ENTRIES);
        (made.shapes, checked(&made.source).err().map(|e| format!("program {i}: {e}\n{}", made.source)))
    });
    let times = |shape| -> usize { results.iter().filter_map(|(shapes, _)| shapes.get(shape)).sum() };
    let rare: Vec<(&str, usize)> = SHAPES.map(|shape| (shape, times(shape))).into_iter().filter(|s| s.1 < 60).collect();
    let failures: Vec<String> = results.into_iter().filter_map(|(_, e)| e).collect();
    let summary: Vec<&str> = failures.iter().map(|f| f.lines().next().unwrap_or("")).collect();
    assert!(failures.is_empty(), "{} programs do not check\n{}\n{}", failures.len(), summary.join("\n"), failures[0]);
    assert!(rare.is_empty(), "200 programs hold too few of these: {rare:?}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_programs_agree_with_the_bytecode() {
    let (solc, anvil) = common::tools();
    let (seed, count) = (setting("LANG_DIFF_SEED", 30), setting("LANG_DIFF_COUNT", 48));
    println!("LANG_DIFF_SEED={seed} LANG_DIFF_COUNT={count}");
    let results = parallel(usize::try_from(count).unwrap(), |i| {
        let mut rng = rng_of(seed, i);
        let made = program(&mut rng, ENTRIES);
        let node = Node::start(&anvil).map_err(|e| format!("{e:#}"));
        node.and_then(|node| compare(&solc, &node, &made, &mut rng)).map_err(|e| (e, made.source))
    });
    let mut total = Tally::default();
    let mut failures = vec![];
    for (i, result) in results.into_iter().enumerate() {
        match result {
            Ok(tally) => total.add(tally),
            Err((e, source)) => failures.push(format!("program {i}: {e}\n--- source of program {i}\n{source}")),
        }
    }
    println!("{total:?}");
    let summary: Vec<&str> = failures.iter().map(|f| f.lines().next().unwrap_or("")).collect();
    assert!(
        failures.is_empty(),
        "LANG_DIFF_SEED={seed}: {} of {count} programs differ\n{}\n{}",
        failures.len(),
        summary.join("\n"),
        failures[0]
    );
    assert!(total.returned > total.rejected, "most calls must reach their end: {total:?}");
}

const BINARY: [&str; 18] =
    ["+", "-", "*", "/", "%", "+%", "-%", "*%", "/%", "&", "|", "^", "==", "!=", "<", "<=", ">", ">="];

/// The words at and beside an integer type's boundaries.
fn boundary_values(ty: &Ty) -> Vec<BigUint> {
    let power = |bits: u16| BigUint::from(1u8) << bits;
    let small = [0u8, 1, 2, 3].map(BigUint::from);
    let own = match ty {
        Ty::Uint(w) => vec![power(w / 2) - 1u8, power(w / 2), power(w - 1), power(*w) - 2u8, power(*w) - 1u8],
        Ty::Int(w) => {
            let min = power(256) - power(w - 1);
            let negative = [1u8, 2, 3].map(|n| power(256) - n);
            let mut own = vec![power(w / 2), power(w - 1) - 2u8, power(w - 1) - 1u8, min.clone() + 1u8, min];
            own.extend(negative);
            own
        }
        _ => unreachable!("integers only"),
    };
    small.into_iter().chain(own).collect()
}

/// One contract per type, with every operator as an entry point, called on every pair of boundary values.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn boundary_operands_agree_with_the_bytecode() {
    let (solc, anvil) = common::tools();
    let widths = [8, 16, 120, 128, 136, 248, 256];
    let types: Vec<Ty> = widths.into_iter().flat_map(|w| [Ty::Uint(w), Ty::Int(w)]).collect();
    let counts = parallel(types.len(), |i| {
        let ty = &types[i];
        let name = spell(ty);
        let mut source = "contract Edges {\n".to_owned();
        for (k, op) in BINARY.iter().enumerate() {
            let result = if k < 12 { name.as_str() } else { "bool" };
            source += &format!("    fn b{k}(a: {name}, b: {name}) external pure -> {result} {{ return a {op} b; }}\n");
        }
        for (k, op) in ["<<", ">>"].iter().enumerate() {
            source += &format!("    fn s{k}(a: {name}, b: uint256) external pure -> {name} {{ return a {op} b; }}\n");
        }
        let unary: &[&str] = if matches!(ty, Ty::Int(_)) { &["~", "-", "-%"] } else { &["~"] };
        for (k, op) in unary.iter().enumerate() {
            source += &format!("    fn u{k}(a: {name}) external pure -> {name} {{ return {op}a; }}\n");
        }
        source += "}\n";
        let program = checked(&source).unwrap();
        let yul = yul::generate(&program, None).unwrap();
        let (Ty::Uint(width) | Ty::Int(width)) = ty else { unreachable!() };
        let values = boundary_values(ty);
        let mut amounts: Vec<BigUint> =
            [0, 1, 7, width - 1, *width, width + 1, 255, 256, 257].map(BigUint::from).into();
        amounts.extend([64u32, 128, 255].map(|bits| BigUint::from(1u8) << bits));
        let mut calls = vec![];
        for entry in &program.entries {
            let selector = &keccak256(program.signature(entry).as_bytes())[..4];
            let second = match entry.name.as_bytes()[0] {
                b's' => amounts.as_slice(),
                b'u' => &values[..1],
                _ => &values,
            };
            for (a, b) in values.iter().flat_map(|a| second.iter().map(move |b| (a, b))) {
                calls.push((entry.name.as_str(), [selector, &to_word(a), &to_word(b)].concat()));
            }
        }
        let node = Node::start(&anvil).unwrap();
        let mut machine = Machine::new(&program, None, Address::ZERO).unwrap();
        for profile in Profile::ALL {
            let compiled = solc::compile(&solc, "Edges.yul", &yul::object(&program), &yul, profile).unwrap();
            let (at, _) = node.deploy(&compiled.creation).unwrap();
            let batch: Vec<(&[u8], u64)> = calls.iter().map(|(_, data)| (data.as_slice(), 0)).collect();
            for ((entry, data), theirs) in calls.iter().zip(node.call_batch(&at, &batch).unwrap()) {
                let ours = match machine.call(node.default_sender(), data).unwrap() {
                    Outcome::Returned { data, .. } => anvil::Outcome::Returned(data),
                    Outcome::Reverted { data } => anvil::Outcome::Reverted(data),
                };
                assert_eq!(ours, theirs, "{name} {entry} 0x{} ({})\n{source}", hex::encode(data), profile.name());
            }
        }
        2 * calls.len()
    });
    println!("{} calls agree", counts.iter().sum::<usize>());
}

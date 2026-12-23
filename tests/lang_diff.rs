//! RFC 0030: random programs run by the interpreter and by the compiled bytecode on Anvil.
//!
//! The ignored tests need the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`). One calls every operator
//! on the boundary values of 14 integer types. The other generates programs, which call themselves, create a child and
//! call a peer that solc compiles from Solidity. It compiles each program under both solc profiles, creates it on a node
//! of its own and sends every call as a transaction. Return or revert bytes, logs, new addresses, balances and the slots
//! written in any account must equal the interpreter's. A third does the same with random nested types, and a fourth
//! with random operations on stored values. `LANG_DIFF_SEED` and `LANG_DIFF_COUNT` choose the programs.

mod common;
#[path = "lang_diff/generate.rs"]
mod generate;
#[path = "common/lang.rs"]
mod lang_common;
#[path = "lang_diff/peer.rs"]
mod peer;
#[path = "lang_interp/precompiles.rs"]
mod precompiles;
#[path = "lang_diff/shapes.rs"]
mod shapes;
#[path = "lang_diff/state.rs"]
mod state;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use num_bigint::BigUint;
use serde_json::{Value, json};

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::interp::{Bytecode, Machine, Outcome, Receipt, RunError, Word, World, Write, create_address};
use barchan::lang::ir::{Program, Region, Ty, panic};
use barchan::lang::yul;
use barchan::tools::anvil::{self, Executed, Mined, Node};
use barchan::tools::solc::{self, Compiled, Profile};
use barchan::word::to_word;

use generate::{Generated, SHAPES, argument, program, spell};
use lang_common::{Rng, checked, compile_solidity, install, parallel};
use shapes::{Shape, Shapes};

const ENTRIES: usize = 8;
const CALLS: usize = 6;
/// The interpreter's steps for one transaction. The generated loops need far fewer.
const FUEL: u64 = 2_000_000;
/// The gas of one call: nearly a block's, since a write in a static call burns all that it was given.
const CALL_GAS: u64 = 29_000_000;
const CHAIN_ID: u64 = 31_337;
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
    /// Deployments that were left early, since a call inside ran out of gas.
    out_of_gas: usize,
    /// Reverts with a reason, a custom error or raw bytes.
    explained: usize,
    creations: usize,
    /// Deployments whose constructor rejected every try, so that no call ran.
    never_created: usize,
    /// Builds whose code is longer than the EVM lets a contract be.
    too_long: usize,
}

impl Tally {
    fn count(&mut self, receipt: &Receipt) {
        match &receipt.result {
            Ok(_) => {
                self.returned += 1;
                self.logs += receipt.logs.len();
                self.writes += receipt.writes.len();
                let born = keccak256(b"Born(uint8,uint256,uint256,uint256)");
                self.creations += receipt.logs.iter().filter(|l| l.log.topics[0] == born).count();
            }
            Err(data) => match data.strip_prefix(&panic::SELECTOR) {
                Some(word) if word.len() == 32 => *self.panicked.entry(word[31]).or_default() += 1,
                _ if data.is_empty() => self.rejected += 1,
                _ => self.explained += 1,
            },
        }
    }

    fn add(&mut self, other: Tally) {
        self.returned += other.returned;
        self.rejected += other.rejected;
        self.logs += other.logs;
        self.writes += other.writes;
        self.out_of_gas += other.out_of_gas;
        self.explained += other.explained;
        self.creations += other.creations;
        self.never_created += other.never_created;
        self.too_long += other.too_long;
        for (code, n) in other.panicked {
            *self.panicked.entry(code).or_default() += n;
        }
    }
}

/// A transaction to the contract.
struct Request {
    data: Vec<u8>,
    value: u64,
}

/// The observable result of one transaction, with the final value of every slot that either side wrote.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    success: bool,
    data: String,
    created: Option<Address>,
    logs: Vec<(Address, Vec<String>, String)>,
    slots: Vec<(Address, String, String)>,
    /// The wei of the contract and of the peer.
    balances: [BigUint; 2],
}

/// The final value of every slot in `slots`: the last write, or else the value before the transaction.
fn finals(writes: &[Write], before: &World, slots: &BTreeSet<(Address, Word)>) -> Vec<(Address, String, String)> {
    let last: BTreeMap<(Address, Word), Word> = writes.iter().map(|w| ((w.address, w.slot), w.word)).collect();
    let old = |(address, slot): &(Address, Word)| before.storage(*address).get(slot).copied().unwrap_or_default();
    let value = |at| last.get(at).copied().unwrap_or_else(|| old(at));
    slots.iter().map(|at| (at.0, hex::encode(at.1), hex::encode(value(at)))).collect()
}

/// The strict encoding of random arguments, now and then with a word that is not canonical or a wrong length.
fn arguments(rng: &mut Rng, params: &[Ty]) -> Vec<u8> {
    let (mut heads, mut tails) = (vec![], vec![]);
    for ty in params {
        let word = if ty.is_dynamic() {
            let len = *rng.pick(&[0usize, 1, 4, 31, 32, 33, 64, 100]);
            let at = BigUint::from(32 * params.len() + tails.len());
            tails.extend(to_word(&len.into()));
            tails.extend((0..len).map(|_| rng.next() as u8));
            tails.resize(tails.len().next_multiple_of(32), 0);
            if rng.below(60) == 0 { at + rng.below(70) } else { at }
        } else if rng.below(60) == 0 {
            rng.bits(256)
        } else {
            argument(rng, ty)
        };
        heads.extend(to_word(&word));
    }
    heads.extend(tails);
    heads
}

/// Every transaction that a program gets after its creation.
fn requests(rng: &mut Rng, program: &Program, made: &Generated) -> Vec<Request> {
    let mut all = vec![];
    for call in 0..ENTRIES * CALLS {
        let entry = &made.entries[call % ENTRIES];
        let listed = program.entries.iter().find(|e| e.name == entry.name).expect("every entry is listed");
        let mut data = keccak256(program.signature(listed).as_bytes())[..4].to_vec();
        data.extend(arguments(rng, &entry.params));
        match rng.below(40) {
            0 => drop(data.pop()),
            1 => data.push(1),
            _ => {}
        }
        let pays = if entry.payable { rng.below(2) == 0 } else { rng.below(30) == 0 };
        all.push(Request { data, value: if pays { rng.below(20) as u64 } else { 0 } });
        if call % 6 == 5 {
            // For `receive` and `fallback`: nothing, too little for a selector, or an unknown one.
            let len = *rng.pick(&[0, 0, 3, 4, 40]);
            let data = (0..len).map(|_| rng.next() as u8).collect();
            all.push(Request { data, value: rng.below(6) as u64 });
        }
    }
    all
}

/// What the constructor gets, until some try succeeds.
fn creations(rng: &mut Rng, made: &Generated) -> Vec<Request> {
    let mut one = || {
        let data = arguments(rng, &made.constructor);
        let pays = if made.payable_constructor { rng.below(3) > 0 } else { rng.below(12) == 0 };
        Request { data, value: if pays { rng.below(50) as u64 } else { 0 } }
    };
    (0..6).map(|_| one()).collect()
}

/// A world with only the peer, which `sender` has created.
fn world<'p>(sender: Address, peer_code: &[u8]) -> World<'p> {
    let mut world = World::new();
    world.fuel = FUEL;
    world.ample_gas = 1_000_000;
    precompiles::install(&mut world);
    world.install_native(peer::address(), peer_code, peer::native);
    world.set_balance(sender, u128::MAX);
    world.set_nonce(sender, 1);
    world
}

/// A node and the interpreter's copy of its accounts.
struct Chain<'p> {
    node: Node,
    world: World<'p>,
    sender: Address,
}

/// Why two results can't be compared, or differ.
enum Trouble {
    /// A call inside ran out of gas, which the interpreter does not count.
    OutOfGas,
    Differs(String),
}

impl From<anyhow::Error> for Trouble {
    fn from(e: anyhow::Error) -> Trouble {
        if e.is::<anvil::OutOfGas>() { Trouble::OutOfGas } else { Trouble::Differs(format!("{e:#}")) }
    }
}

impl<'p> Chain<'p> {
    fn start(anvil: &Path, peer: &Compiled) -> Result<Chain<'p>, Trouble> {
        let mut node = Node::start(anvil)?;
        node.set_call_gas(CALL_GAS);
        let (at, code) = node.deploy(&peer.creation)?;
        assert_eq!(at, peer::ADDRESS, "the programs name the peer's address");
        let sender = node.default_sender();
        Ok(Chain { world: world(sender, &code), node, sender })
    }

    /// Asks the node for one JSON value.
    fn ask(&self, method: &str, params: Value) -> Value {
        let request = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
        let response: Value = ureq::post(self.node.url()).send_json(request).unwrap().into_json().unwrap();
        response["result"].clone()
    }

    /// Gives the interpreter the environment of the transaction just mined.
    fn copy_environment(&mut self, mined: &Mined) {
        let block = self.ask("eth_getBlockByNumber", json!(["latest", false]));
        let text = |name: &str| block[name].as_str().unwrap_or_else(|| panic!("the block has no {name}"));
        let number = |name: &str| u64::from_str_radix(&text(name)[2..], 16).unwrap();
        let word = |name: &str| -> Word { hex::decode(&text(name)[2..]).unwrap().try_into().unwrap() };
        let env = &mut self.world.env;
        env.number = number("number");
        env.timestamp = number("timestamp");
        env.gas_limit = number("gasLimit");
        env.base_fee = number("baseFeePerGas").into();
        env.prev_randao = word("mixHash");
        env.coinbase = Address::parse(&text("miner").to_lowercase()).unwrap();
        env.block_hashes = [(env.number - 1, word("parentHash"))].into();
        env.gas_price = mined.fee / u128::from(mined.gas_used);
        env.chain_id = CHAIN_ID;
    }

    /// Compares one transaction of the node with the interpreter's. `at` is the contract, and `before` the world
    /// without the transaction.
    fn compare(
        &self,
        before: &World,
        mined: &Mined,
        ours: &Receipt,
        created: Option<Address>,
        at: Address,
    ) -> Result<(), Trouble> {
        let trace = self.node.trace(&mined.hash)?;
        let stores: Vec<Write> = trace
            .committed
            .iter()
            .map(|c| Write {
                address: c.owner.unwrap_or(at),
                region: Region::Persistent,
                slot: c.store.slot,
                word: c.store.value,
            })
            .collect();
        let written: Vec<Write> = ours.writes.iter().filter(|w| w.region == Region::Persistent).cloned().collect();
        let slots = written.iter().chain(&stores).map(|w| (w.address, w.slot)).collect();
        let (success, bytes) = match &ours.result {
            // A creation returns its code, so only its revert data is comparable.
            Ok(_) if ours.created.is_some() => (true, &trace.output),
            Ok(data) => (true, data),
            Err(data) => (false, data),
        };
        let show = |address: Address, topics: &[Word], data: &[u8]| {
            (address, topics.iter().map(hex::encode).collect(), hex::encode(data))
        };
        let accounts = [at, peer::address()];
        let ours = Seen {
            success,
            data: hex::encode(bytes),
            created: ours.created,
            logs: ours.logs.iter().map(|l| show(l.address, &l.log.topics, &l.log.data)).collect(),
            slots: finals(&written, before, &slots),
            balances: accounts.map(|a| self.world.balance(a)),
        };
        let mut balances = [BigUint::ZERO, BigUint::ZERO];
        for (balance, account) in balances.iter_mut().zip(accounts) {
            *balance = self.node.balance(&account)?.into();
        }
        let theirs = Seen {
            success: mined.success,
            data: hex::encode(&trace.output),
            created,
            logs: mined.logs.iter().map(|l| show(l.address, &l.topics, &l.data)).collect(),
            slots: finals(&stores, before, &slots),
            balances,
        };
        if ours == theirs {
            return Ok(());
        }
        let inside = self.node.inside(&[Executed::Transaction(&mined.hash)])?;
        if inside[0].halts.iter().any(|halt| halt.why.to_lowercase().replace(' ', "").contains("outofgas")) {
            return Err(Trouble::OutOfGas);
        }
        Err(Trouble::Differs(format!("\ninterpreter {ours:#?}\nbytecode {theirs:#?}\nhalts {:?}", inside[0].halts)))
    }

    /// Creates the contract with the first arguments that its constructor accepts.
    fn create(
        &mut self,
        program: &'p Program,
        creation: &[u8],
        tries: &[Request],
        tally: &mut Tally,
    ) -> Result<Option<Address>, Trouble> {
        for Request { data, value } in tries {
            let made = self.node.create_from(&self.sender, &[creation, data].concat(), *value)?;
            self.copy_environment(&made.mined);
            let expected = create_address(self.sender, self.world.nonce(self.sender));
            let before = self.world.clone();
            let ours = self.world.create(self.sender, program, None, &(*value).into(), data);
            let ours = ours.map_err(|e| Trouble::Differs(format!("the constructor: {e}")))?;
            let at = made.address.as_deref().map(Address::parse).transpose()?;
            self.compare(&before, &made.mined, &ours, at, expected)
                .map_err(|e| e.context(&format!("the constructor with {value} wei and 0x{}", hex::encode(data))))?;
            tally.count(&ours);
            if let Some(at) = at {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    fn send(&mut self, at: Address, Request { data, value }: &Request, tally: &mut Tally) -> Result<(), Trouble> {
        let mined = self.node.transact(&at.to_string(), data, *value)?;
        self.copy_environment(&mined);
        let before = self.world.clone();
        let ours = self.world.transact(self.sender, at, &(*value).into(), data);
        let ours = ours.map_err(|e| Trouble::Differs(e.to_string()))?;
        self.compare(&before, &mined, &ours, None, at)?;
        tally.count(&ours);
        Ok(())
    }
}

impl Trouble {
    fn context(self, what: &str) -> Trouble {
        if let Trouble::Differs(e) = self { Trouble::Differs(format!("{what}: {e}")) } else { self }
    }
}

/// Runs one program both ways. `Err` explains the first difference.
fn compare(solc: &Path, anvil: &Path, peer: &Compiled, made: &Generated, rng: &mut Rng) -> Result<Tally, String> {
    let program = made.check()?;
    let child = made.child()?;
    let mut tally = Tally::default();
    let tries = creations(rng, made);
    let requests = requests(rng, &program, made);
    let mut created = false;
    for profile in Profile::ALL {
        let compile = |program: &Program| {
            let yul = yul::generate(program, None, profile)
                .map_err(|e| format!("generate {} ({}): {e:#}", program.name, profile.name()))?;
            solc::compile(solc, "Fuzz.yul", &yul::object(program), &yul, profile)
                .map_err(|e| format!("solc ({}): {e:#}", profile.name()))
        };
        let compiled = match compile(&program) {
            // solc's optimizer found it, and the unoptimized build before has to agree.
            Err(e) if e.contains("a constructor of the program always reverts") && !created => {
                tally.never_created += 1;
                continue;
            }
            compiled => compiled?,
        };
        if compiled.runtime.len() > MAX_CODE {
            tally.too_long += 1;
            continue;
        }
        let child = compile(&child)?;
        let named = |e: Trouble, what: &str| match e {
            Trouble::OutOfGas => String::new(),
            Trouble::Differs(e) => format!("({}) {what}: {e}", profile.name()),
        };
        let mut chain = Chain::start(anvil, peer).map_err(|e| named(e, "the node"))?;
        let bytes = Bytecode { creation: child.creation, runtime: child.runtime, immutables: child.immutables };
        chain.world.set_bytecode(move |program| (program.name == "Child").then(|| bytes.clone()));
        let at = match chain.create(&program, &compiled.creation, &tries, &mut tally) {
            Ok(Some(at)) => at,
            Ok(None) => {
                tally.never_created += 1;
                continue;
            }
            Err(e) => return Err(named(e, "")),
        };
        created = true;
        for (i, request) in requests.iter().enumerate() {
            match chain.send(at, request, &mut tally) {
                Ok(()) => {}
                // The two sides now hold different states, so the rest of this deployment can't be compared.
                Err(Trouble::OutOfGas) => {
                    tally.out_of_gas += 1;
                    break;
                }
                Err(e) => {
                    let what = format!("request {i}, {} wei and 0x{}", request.value, hex::encode(&request.data));
                    return Err(named(e, &what));
                }
            }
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
        let failed = made.check().err().map(|e| format!("program {i}: {e}\n{}", made.source));
        (made.shapes, failed)
    });
    let times = |shape| -> usize { results.iter().filter_map(|(shapes, _)| shapes.get(shape)).sum() };
    let rare: Vec<(&str, usize)> = SHAPES.map(|shape| (shape, times(shape))).into_iter().filter(|s| s.1 < 60).collect();
    let failures: Vec<String> = results.into_iter().filter_map(|(_, e)| e).collect();
    let summary: Vec<&str> = failures.iter().map(|f| f.lines().next().unwrap_or("")).collect();
    assert!(failures.is_empty(), "{} programs do not check\n{}\n{}", failures.len(), summary.join("\n"), failures[0]);
    assert!(rare.is_empty(), "200 programs hold too few of these: {rare:?}");
}

/// The programs of random state operations check, and hold each operation often.
#[test]
fn random_state_programs_check() {
    let sources = parallel(100, |i| {
        let source = state::program(&mut rng_of(35, i)).source;
        if let Err(e) = checked(&source) {
            panic!("program {i}: {e}\n{source}");
        }
        source
    });
    let operations =
        [".push(p", ".push();", ".pop();", "delete ", ") = (", " = old;", "%= ", "transient ", "uint256 => "];
    for operation in operations {
        let times: usize = sources.iter().map(|s| s.matches(operation).count()).sum();
        assert!(times >= 100, "100 programs hold `{operation}` {times} times");
    }
}

/// One seed gives one program, and another gives another.
#[test]
fn a_seed_fixes_its_program() {
    let source = |seed, i| program(&mut rng_of(seed, i), ENTRIES).source;
    let state = |seed, i| state::program(&mut rng_of(seed, i)).source;
    for source in [&source as &dyn Fn(u64, usize) -> String, &state] {
        assert_eq!(source(7, 3), source(7, 3));
        assert_ne!(source(7, 3), source(7, 4));
    }
}

/// The interpreter finishes every program, without a node: none reaches a limit or a question that it can't answer.
#[test]
fn random_programs_run() {
    let results = parallel(200, |i| {
        let mut rng = rng_of(7, i);
        let made = program(&mut rng, ENTRIES);
        let p = made.check().unwrap();
        let sender = Address([0xaa; 20]);
        let mut tally = Tally::default();
        let mut world = world(sender, &[0xfe]);
        (world.env.number, world.env.block_hashes) = (9, [(8, [8; 32])].into());
        world.set_bytecode(|p| {
            Some(Bytecode {
                creation: p.name.clone().into(),
                runtime: vec![],
                immutables: solc::ImmutableReferences::new(),
            })
        });
        let fail = |e: RunError| panic!("program {i}: {e}\n{}", made.source);
        let mut at = None;
        for Request { data, value } in creations(&mut rng, &made) {
            let receipt = world.create(sender, &p, None, &value.into(), &data).unwrap_or_else(fail);
            tally.count(&receipt);
            at = receipt.created;
            if at.is_some() {
                break;
            }
        }
        let Some(at) = at else {
            tally.never_created += 1;
            return tally;
        };
        for Request { data, value } in requests(&mut rng, &p, &made) {
            tally.count(&world.transact(sender, at, &value.into(), &data).unwrap_or_else(fail));
        }
        tally
    });
    let mut total = Tally::default();
    results.into_iter().for_each(|tally| total.add(tally));
    println!("{total:?}");
    assert!(total.returned > total.rejected, "most calls must reach their end: {total:?}");
    assert!(total.explained > 100 && total.creations > 100, "{total:?}");
}

fn compile_peer(solc: &Path) -> Compiled {
    let source = [("Peer.sol".to_owned(), peer::SOLIDITY.to_owned())];
    compile_solidity(solc, &source, &[("Peer.sol", "Peer")], Profile::Default).unwrap().remove(0)
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_programs_agree_with_the_bytecode() {
    let (solc, anvil) = common::tools();
    let (seed, count) = (setting("LANG_DIFF_SEED", 30), setting("LANG_DIFF_COUNT", 48));
    println!("LANG_DIFF_SEED={seed} LANG_DIFF_COUNT={count}");
    let peer = compile_peer(&solc);
    let results = parallel(usize::try_from(count).unwrap(), |i| {
        let mut rng = rng_of(seed, i);
        let made = program(&mut rng, ENTRIES);
        compare(&solc, &anvil, &peer, &made, &mut rng).map_err(|e| (e, made.source))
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
        let mut source = "contract Edges layout whole {\n".to_owned();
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
            let yul = yul::generate(&program, None, profile).unwrap();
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

/// Runs every entry of one program of random types both ways, twice over. `Err` explains the first difference.
fn compare_shapes(solc: &Path, anvil: &Path, peer: &Compiled, made: &Shapes, rng: &mut Rng) -> Result<Tally, String> {
    let program = checked(&made.source)?;
    let what = |what: &str, e: Trouble| match e {
        Trouble::OutOfGas => format!("{what} ran out of gas"),
        Trouble::Differs(e) => format!("{what}: {e}"),
    };
    let mut chain = Chain::start(anvil, peer).map_err(|e| what("the node", e))?;
    chain.world.fuel = 10 * FUEL;
    let mut deployed = vec![];
    for (i, profile) in Profile::ALL.into_iter().enumerate() {
        let yul = yul::generate(&program, None, profile).map_err(|e| format!("generate: {e:#}"))?;
        let compiled = solc::compile(solc, "Fuzz.yul", &yul::object(&program), &yul, profile)
            .map_err(|e| format!("solc ({}): {e:#}", profile.name()))?;
        let at = Address::parse(&install(&chain.node, i, &compiled.runtime)).unwrap();
        chain.world.install(at, &program, None).map_err(|e| format!("{e:#}"))?;
        deployed.push((profile, at));
    }
    let mut tally = Tally::default();
    for call in 0..2 * made.len() {
        let (name, mut data) = made.call(call % made.len(), rng);
        let listed = program.entries.iter().find(|e| e.name == name).expect("every entry is listed");
        data.splice(0..0, keccak256(program.signature(listed).as_bytes())[..4].iter().copied());
        let request = Request { data, value: 0 };
        for (profile, at) in &deployed {
            let call = format!("{name} with 0x{} ({})", hex::encode(&request.data), profile.name());
            chain.send(*at, &request, &mut tally).map_err(|e| what(&call, e))?;
        }
    }
    Ok(tally)
}

/// Runs programs that `make` gives both ways, by default `count` from `seed`.
fn compare_many(seed: u64, count: u64, make: fn(&mut Rng) -> Shapes) {
    let (solc, anvil) = common::tools();
    let (seed, count) = (setting("LANG_DIFF_SEED", seed), setting("LANG_DIFF_COUNT", count));
    println!("LANG_DIFF_SEED={seed} LANG_DIFF_COUNT={count}");
    let peer = compile_peer(&solc);
    let results = parallel(usize::try_from(count).unwrap(), |i| {
        let mut rng = rng_of(seed, i);
        let made = make(&mut rng);
        compare_shapes(&solc, &anvil, &peer, &made, &mut rng).map_err(|e| (e, made.source))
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

/// RFC 0034: every kind of value, in every place that takes one.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_types_agree_with_the_bytecode() {
    compare_many(34, 48, Shapes::random);
}

/// What a contract keeps between calls: packed, transient and inherited fields that grow, shrink and are cleared.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_state_agrees_with_the_bytecode() {
    compare_many(35, 24, state::program);
}

/// The slot after the last one is slot 0, so each of these arrays ends at a lower slot than it starts at.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn arrays_that_end_at_the_last_slot_agree_with_the_bytecode() {
    let (solc, anvil) = common::tools();
    let source = "struct P { a: uint256, small: [uint8; 33] }
        contract Fuzz layout packed at 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3 {
            storage x: uint256;
            storage rows: [[P; 2]; 2];
            fn fill(i: uint256) external {
                x = i;
                for r in 0..2 { for c in 0..2 { rows[r][c].a = i | 1; rows[r][c].small[32] = 7; } }
            }
            fn wipe_row(i: uint256) external { delete rows[i % 2]; }
            fn read() external view -> [[P; 2]; 2] { return rows; }
            fn wipe() external { delete rows; }
        }";
    let word = || vec![Shape::Word("uint256".to_owned(), 256)];
    let calls = [
        ("fill", word()),
        ("wipe_row", word()),
        ("read", vec![]),
        ("fill", word()),
        ("wipe", vec![]),
        ("read", vec![]),
    ];
    let made = Shapes::new(source.to_owned(), calls.map(|(name, shapes)| (name.to_owned(), shapes)).into());
    let tally = compare_shapes(&solc, &anvil, &compile_peer(&solc), &made, &mut rng_of(36, 0)).unwrap();
    assert_eq!((tally.returned, tally.rejected), (24, 0), "{tally:?}");
}

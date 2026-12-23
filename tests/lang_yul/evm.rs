//! Value, calls, failures, creation and `bytes`, compared with Solidity.
//!
//! Each script runs on four nodes of its own: a Barchan program and the Solidity contract that says the same, each under
//! both profiles. The nodes start alike, so addresses, blocks and balances agree, and every reply, log and stored word
//! must be the same to the byte. The other contracts of a script are the same Solidity code on every node. A script also
//! says how each step ends (`good`, `bad`), so that a step which fails everywhere cannot pass for agreement.

use std::path::{Path, PathBuf};

use num_bigint::BigUint;
use serde_json::{Value, json};

use barchan::codegen::abi::{keccak256, selector};
use barchan::lang::ir::Program;
use barchan::lang::yul;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::{self, Compiled, Profile};
use barchan::word::to_word;

use crate::common::tools;
use crate::lang_common::{barchan_yul, check_files, compile_solidity, panic_data, parallel, show};
use crate::{big, int};

/// One argument of a call.
#[derive(Clone)]
pub enum A {
    /// A word.
    W(BigUint),
    /// A `bytes` or `string`.
    B(Vec<u8>),
}

pub fn w(n: usize) -> A {
    A::W(big(n))
}

pub fn b(bytes: impl AsRef<[u8]>) -> A {
    A::B(bytes.as_ref().to_vec())
}

/// An address as an argument.
pub fn at(address: &str) -> A {
    A::W(number(address))
}

pub fn number(address: &str) -> BigUint {
    BigUint::parse_bytes(address.trim_start_matches("0x").as_bytes(), 16).unwrap()
}

/// The ABI encoding of `args`.
pub fn encoded(args: &[A]) -> Vec<u8> {
    let (mut head, mut tail) = (vec![], vec![]);
    for arg in args {
        match arg {
            A::W(n) => head.extend(to_word(n)),
            A::B(bytes) => {
                head.extend(to_word(&big(32 * args.len() + tail.len())));
                tail.extend(to_word(&big(bytes.len())));
                tail.extend(bytes);
                tail.resize(tail.len().next_multiple_of(32), 0);
            }
        }
    }
    [head, tail].concat()
}

/// The calldata of a call.
pub fn data(signature: &str, args: &[A]) -> Vec<u8> {
    [selector(signature).as_slice(), &encoded(args)].concat()
}

pub fn source(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lang_yul/evm").join(file)
}

/// Contract `name` of the Solidity file `file`.
pub fn solidity(file: &str, name: &str, profile: Profile) -> Compiled {
    let text = std::fs::read_to_string(source(file)).unwrap();
    let built = compile_solidity(&tools().0, &[(file.to_owned(), text)], &[(file, name)], profile);
    built.unwrap_or_else(|e| panic!("{file}: {e}")).remove(0)
}

/// The program in `file`.
pub fn barchan(file: &str, profile: Profile) -> Compiled {
    let (object, yul) = barchan_yul(&source(file), None, profile).unwrap_or_else(|e| panic!("{file}: {e}"));
    solc::compile(&tools().0, "program.yul", &object, &yul, profile)
        .unwrap_or_else(|e| panic!("{file} {profile}: {e:#}"))
}

/// A program given as text.
pub fn barchan_text(files: &[(&str, &str)], profile: Profile) -> Compiled {
    let program: Program = check_files(files).unwrap_or_else(|e| panic!("{e}"));
    let yul = yul::generate(&program, None, profile).unwrap();
    solc::compile(&tools().0, "program.yul", &yul::object(&program), &yul, profile)
        .unwrap_or_else(|e| panic!("{profile}: {e:#}\n{yul}"))
}

/// A Solidity contract given as text.
pub fn solidity_text(text: &str, name: &str, profile: Profile) -> Compiled {
    let text = format!("pragma solidity 0.8.30;\n{text}");
    let built = compile_solidity(&tools().0, &[("a.sol".to_owned(), text)], &[("a.sol", name)], profile);
    built.unwrap_or_else(|e| panic!("{name}: {e}")).remove(0)
}

/// One node, and what happened on it.
pub struct World {
    pub node: Node,
    pub name: String,
    log: Vec<String>,
}

const GENESIS: u64 = 1_700_000_000;

impl World {
    pub fn new(name: String) -> World {
        let mut node = Node::start_at(&tools().1, GENESIS).unwrap();
        node.set_call_gas(20_000_000);
        World { node, name, log: vec![] }
    }

    pub fn rpc(&self, method: &str, params: Value) -> Value {
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
        let mut reply: Value = ureq::post(self.node.url()).send_json(body).unwrap().into_json().unwrap();
        assert!(reply.get("error").is_none(), "{method}: {reply}");
        reply["result"].take()
    }

    /// The code installed at `address`.
    pub fn code(&self, address: &str) -> Vec<u8> {
        let code = self.rpc("eth_getCode", json!([address, "latest"]));
        hex::decode(code.as_str().unwrap().trim_start_matches("0x")).unwrap()
    }

    /// Creates a contract with `value` wei. `None` when its constructor reverts.
    pub fn create(&mut self, creation: &[u8], args: &[A], value: u64) -> Option<String> {
        self.create_raw(&[creation, &encoded(args)].concat(), value)
    }

    pub fn create_raw(&mut self, data: &[u8], value: u64) -> Option<String> {
        let from = self.rpc("eth_accounts", json!([]))[0].clone();
        let tx = json!({ "from": from, "data": format!("0x{}", hex::encode(data)), "value": format!("0x{value:x}"), "gas": "0x989680" });
        let hash = self.rpc("eth_sendTransaction", json!([tx]));
        self.rpc("evm_mine", json!([]));
        let receipt = self.rpc("eth_getTransactionReceipt", json!([hash]));
        let made = (receipt["status"] == "0x1").then(|| receipt["contractAddress"].as_str().unwrap().to_owned());
        self.log.push(format!("created {made:?} {}", receipt["logs"]));
        made
    }

    fn step(&mut self, to: &str, data: &[u8], value: u64) -> bool {
        // The reply comes from a call, and the effects from a transaction.
        let outcome = self.node.call(to, data, value).unwrap();
        let mined = self.node.transact(to, data, value).unwrap();
        let what = format!("{} wei, 0x{}", value, hex::encode(data));
        assert_eq!(matches!(outcome, Outcome::Returned(_)), mined.success, "{}: {what}: {}", self.name, show(&outcome));
        let logs: Vec<String> = mined
            .logs
            .iter()
            .map(|l| {
                format!(
                    "{:?} {:?} {}",
                    l.address,
                    l.topics.iter().map(hex::encode).collect::<Vec<_>>(),
                    hex::encode(&l.data)
                )
            })
            .collect();
        self.log.push(format!("{what}\n    {}\n    logs {logs:?}", show(&without_allocation(outcome))));
        mined.success
    }

    pub fn raw(&mut self, to: &str, data: &[u8], value: u64) -> bool {
        self.step(to, data, value)
    }

    /// A transaction that must succeed.
    pub fn good(&mut self, to: &str, signature: &str, args: &[A], value: u64) {
        let done = self.step(to, &data(signature, args), value);
        assert!(done, "{}: {signature} failed:\n{}", self.name, self.log.last().unwrap());
    }

    /// A transaction that must revert.
    pub fn bad(&mut self, to: &str, signature: &str, args: &[A], value: u64) {
        let done = self.step(to, &data(signature, args), value);
        assert!(!done, "{}: {signature} succeeded:\n{}", self.name, self.log.last().unwrap());
    }

    /// Records the first words of storage, `extra` ones and the balance.
    pub fn state(&mut self, of: &str, extra: &[[u8; 32]]) {
        let slots = (0..4).map(|i| to_word(&big(i))).chain(extra.iter().copied());
        let words: Vec<String> = slots.map(|s| hex::encode(self.node.storage_word(of, &s).unwrap())).collect();
        let balance = self.rpc("eth_getBalance", json!([of, "latest"]));
        self.log.push(format!("state of {of}: {words:?} {balance}"));
    }

    /// The reply of a call that must succeed.
    pub fn read(&self, to: &str, signature: &str, args: &[A]) -> Vec<u8> {
        match self.node.call(to, &data(signature, args), 0).unwrap() {
            Outcome::Returned(d) => d,
            other => panic!("{}: {signature}: {}", self.name, show(&other)),
        }
    }
}

/// Solidity panics with 0x41 before it finds that a `bytes` of 2^64 bytes or more is not in the data, if it decodes to
/// memory. The language reverts with no data, as Solidity does for a shorter length and for `calldata`.
fn without_allocation(outcome: Outcome) -> Outcome {
    if outcome == Outcome::Reverted(panic_data(0x41)) { Outcome::Reverted(vec![]) } else { outcome }
}

/// The code under test on each node.
pub fn sides<T: Send>(
    barchan: impl Fn(Profile) -> T + Sync,
    solidity: impl Fn(Profile) -> T + Sync,
) -> Vec<(String, T)> {
    parallel(4, |i| {
        let profile = Profile::ALL[i % 2];
        if i < 2 {
            (format!("Solidity, {profile}"), solidity(profile))
        } else {
            (format!("Barchan, {profile}"), barchan(profile))
        }
    })
}

/// Runs `script` on every node with the creation code under test, and compares what happened.
pub fn compare<T: Sync>(sides: &[(String, T)], script: impl Fn(&mut World, &T) + Sync) {
    let logs = parallel(sides.len(), |i| {
        let mut world = World::new(sides[i].0.clone());
        script(&mut world, &sides[i].1);
        (world.name.clone(), world.log.clone())
    });
    let (_, expected) = &logs[0];
    let mut wrong = vec![];
    for (name, log) in &logs[1..] {
        assert_eq!(log.len(), expected.len(), "{name}");
        for (got, want) in log.iter().zip(expected).filter(|(got, want)| got != want) {
            let brief =
                |text: &str| text.lines().map(|l| l.chars().take(600).collect::<String>() + "\n").collect::<String>();
            wrong.push(format!("{name}:\n  {}Solidity:\n  {}", brief(got), brief(want)));
        }
    }
    assert!(wrong.is_empty(), "{} steps differ:\n{}", wrong.len(), wrong[..wrong.len().min(6)].join("\n\n"));
    println!("{} steps on each node", expected.len());
}

/// Bytes that differ from each other and from zero.
pub fn pattern(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 7 + 1) as u8 | 1).collect()
}

/// A keccak preimage slot: the entry at `key` of the mapping at `slot`.
pub fn entry(slot: usize, key: &str) -> [u8; 32] {
    keccak256(&[to_word(&number(key)), to_word(&big(slot))].concat())
}

const LENGTHS: [usize; 9] = [0, 1, 4, 31, 32, 33, 64, 95, 200];

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn the_transaction_and_block_are_the_real_ones() {
    let sides = sides(|p| barchan("env.barchan", p), |p| solidity("env.sol", "Env", p));
    let probe = solidity("env.sol", "Env", Profile::Default).creation;
    compare(&sides, |world, code: &Compiled| {
        let env = world.create(&code.creation, &[], 1000).unwrap();
        let probe = world.create(&probe, &[], 0).unwrap();
        world.rpc("anvil_setCoinbase", json!(["0x00000000000000000000000000000000c0ffee00"]));
        world.rpc("evm_mine", json!([]));
        // `prevrandao` is random on each node, so a second contract on the same node is the oracle.
        let chain = world.read(&env, "chain()", &[]);
        assert_eq!(chain, world.read(&probe, "chain()", &[]), "{}", world.name);
        let words: Vec<&[u8]> = chain.chunks(32).collect();
        assert_eq!(words[0], to_word(&BigUint::from(3u8)), "the block number");
        assert_eq!(words[2], to_word(&big(31337)), "the chain");
        assert_eq!(words[7], to_word(&number("c0ffee00")), "the fee recipient");
        for n in 0..6 {
            let args = [w(n)];
            let hashes = world.read(&env, "hashes_of(uint256)", &args);
            assert_eq!(hashes, world.read(&probe, "hashes_of(uint256)", &args), "{}: block {n}", world.name);
        }
        assert_eq!(world.read(&env, "gas_falls()", &[]), to_word(&big(1)));

        for len in LENGTHS {
            world.good(&env, "message(uint256,bytes)", &[w(len), b(pattern(len))], len as u64);
        }
        // More calldata than the arguments need is still `msg.data`.
        let extra = [data("message(uint256,bytes)", &[w(3), b("abc")]), vec![9; 5]].concat();
        assert!(world.raw(&env, &extra, 3));
        world.good(&env, "own()", &[], 0);
        let empty = "0x000000000000000000000000000000000000dead".to_owned();
        let from = world.rpc("eth_accounts", json!([]))[1].as_str().unwrap().to_owned();
        for who in [&probe, &empty, &from, &"0x0000000000000000000000000000000000000002".to_owned()] {
            world.good(&env, "account(address)", &[at(who)], 0);
        }
        world.state(&env, &[]);
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn hashes_and_encodings_match() {
    let sides = sides(|p| barchan("env.barchan", p), |p| solidity("env.sol", "Env", p));
    compare(&sides, |world, code: &Compiled| {
        let env = world.create(&code.creation, &[], 0).unwrap();
        for len in LENGTHS {
            world.good(&env, "digests(bytes)", &[b(pattern(len))], 0);
            world.good(&env, "logs(bytes,bytes32)", &[b(pattern(len)), w(len)], 0);
        }
        // The signature that the Solidity compiler's own tests recover, and spoiled ones.
        let [h, r, s] = [
            "18c547e4f7b0f325ad1e56f57e26c745b09a3e503d86e00e5255ff7f715d3d1c",
            "73b1693892219d736caba55bdb67216e485557ea6b6af75f37096c9aa6a5a75f",
            "eeb940b1d03b21e36b0e47e79769f095fe2ab855bd91e3a38756b7d75a9c4549",
        ]
        .map(|t| A::W(BigUint::parse_bytes(t.as_bytes(), 16).unwrap()));
        for v in [28, 27, 0, 255] {
            world.good(&env, "recover(bytes32,uint8,bytes32,bytes32)", &[h.clone(), w(v), r.clone(), s.clone()], 0);
        }
        world.good(&env, "recover(bytes32,uint8,bytes32,bytes32)", &[h, w(28), w(0), s], 0);

        for (i, len) in LENGTHS.into_iter().enumerate() {
            let (bytes, text) = (b(pattern(len)), b(pattern(LENGTHS[(i * 4 + 3) % 9])));
            let args = |a: usize| {
                let t = A::W(BigUint::from(0x00ab_cdefu32) << 232u32);
                let who = A::W((big(1) << 159u32) + 5u8);
                [w(a), bytes.clone(), A::W(int(-2 - i as i64)), text.clone(), w(i % 2), t, who, w(i % 3)]
            };
            world.good(&env, "encodes(uint256,bytes,int16,string,bool,bytes3,address,uint8)", &args(i), 0);
            world.good(&env, "packs(uint24,bytes,int16,string,bool,bytes3,address,uint8)", &args(0xab_cd00 + i), 0);
            world.bad(&env, "packs(uint24,bytes,int16,string,bool,bytes3,address,uint8)", &args(1 << 24), 0);
            let selector = A::W(BigUint::from(0x1234_5678u32) << 224u32);
            world.good(&env, "messages(uint256,bytes,bool,bytes4)", &[w(i), bytes.clone(), w(1), selector], 0);
            world.good(&env, "nested(bytes,string)", &[bytes.clone(), text.clone()], 0);
            world.good(&env, "converts(bytes)", std::slice::from_ref(&bytes), 0);
            world.good(&env, "grows(bytes,uint256)", &[bytes.clone(), w(i)], 0);
            world.good(&env, "picks(bool,bytes,bytes)", &[w(i % 2), bytes.clone(), text.clone()], 0);
            world.good(&env, "picks(bool,bytes,bytes)", &[w(1), bytes.clone(), bytes.clone()], 0);
            world.good(&env, "keeps_twice(bytes,bytes)", &[bytes.clone(), text.clone()], 0);
            world.good(&env, "repeats_out(bytes,uint256)", &[bytes.clone(), w(i % 4)], 0);
        }
        world.good(&env, "packs_words(uint8,uint256,int256)", &[w(200), A::W(int(-1)), A::W(int(-9))], 0);
        for f in ["nothing()", "texts()", "texts_too()"] {
            world.good(&env, f, &[], 0);
        }
    });
}

/// Encodings of `(uint256, bytes, int16, string, address)`, most of them malformed.
fn encodings() -> Vec<Vec<u8>> {
    let good = encoded(&[w(7), b(pattern(33)), A::W(int(-3)), b("hello"), w(0xbeef)]);
    let put = |i: usize, v: &BigUint| {
        let mut d = good.clone();
        d[32 * i..][..32].copy_from_slice(&to_word(v));
        d
    };
    let huge = [int(-1), int(-32), int(-31), int(-64), big(1) << 255u32, big(1) << 64u32, (big(1) << 64u32) - 1u8];
    let mut out = vec![vec![], vec![0; 32], good.clone(), [good.clone(), vec![0xff; 40]].concat()];
    out.extend([1, 27, 28, 32, 60, 64, 65, 160, 200].map(|n| good[..good.len() - n].to_vec()));
    let end = good.len();
    let offsets =
        [0, 1, 32, 64, 159, 161, 256, end - 65, end - 64, end - 33, end - 32, end - 31, end - 1, end, end + 1];
    for v in offsets.map(big).into_iter().chain(huge.clone()) {
        out.push(put(1, &v));
        out.push(put(3, &v));
    }
    // The first length is word 5 and the second word 8. Bytes to the end of the data count.
    for v in [0, 1, 31, 32, 64, 95, 96, 127, 128, 129, 200].map(big).into_iter().chain(huge.clone()) {
        out.push(put(5, &v));
        out.push(put(8, &v));
    }
    for v in [int(32767), int(32768), int(-32768), int(-32769)] {
        out.push(put(2, &v));
    }
    out.push(put(4, &(big(1) << 160u32)));
    out
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn malformed_encodings_are_refused() {
    let sides = sides(|p| barchan("env.barchan", p), |p| solidity("env.sol", "Env", p));
    compare(&sides, |world, code: &Compiled| {
        let env = world.create(&code.creation, &[], 0).unwrap();
        let mut taken = 0;
        for d in encodings() {
            taken += usize::from(world.raw(&env, &data("decodes(bytes)", &[b(&d)]), 0));
            for f in
                ["decodes_words(bytes)", "decodes_bytes(bytes)", "decodes_and_drops(bytes)", "decodes_in_place(bytes)"]
            {
                world.raw(&env, &data(f, &[b(&d)]), 0);
            }
            // The same bytes as arguments. Only the types of the parameters matter here.
            world.raw(&env, &[selector("nested(bytes,string)").as_slice(), &d].concat(), 0);
            world.raw(&env, &[selector("messages(uint256,bytes,bool,bytes4)").as_slice(), &d].concat(), 0);
        }
        assert!((20..60).contains(&taken), "{taken}");
        for d in [
            encoded(&[b("ab"), b("cd")]),
            encoded(&[b(pattern(70)), b("")]),
            // Two offsets to one value, and a value inside the head.
            [to_word(&big(64)), to_word(&big(64)), to_word(&big(2)), [0x61; 32]].concat(),
            [to_word(&big(32)), to_word(&big(0)), to_word(&big(3)), [0x61; 32]].concat(),
        ] {
            world.good(&env, "decodes_in_place(bytes)", &[b(&d)], 0);
        }
        let words = |a: usize, f: usize, t: BigUint, m: usize| encoded(&[w(a), w(f), A::W(t), w(m)]);
        let t = big(0xab_cdef) << 232u32;
        world.good(&env, "decodes_words(bytes)", &[b(words(255, 1, t.clone(), 2))], 0);
        for d in [
            words(256, 1, t.clone(), 2),
            words(255, 2, t.clone(), 2),
            words(255, 1, &t + 1u8, 2),
            words(255, 1, t.clone(), 3),
            words(255, 1, t, 2)[..127].to_vec(),
        ] {
            world.bad(&env, "decodes_words(bytes)", &[b(d)], 0);
        }
    });
}

/// Solidity cannot compile the like of this one without its other code generator, so the expectation is written here.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn many_dynamic_parameters_fit() {
    let parts: Vec<Vec<u8>> = (0..10).map(|i| pattern(i * 13)).collect();
    let args: Vec<A> = (0..10).map(|i| if i == 4 || i == 8 { w(i + 40) } else { b(&parts[i]) }).collect();
    let want = encoded(&[
        b([&parts[0][..], &parts[1], &parts[2]].concat()),
        w(13 + 48),
        b(encoded(&[args[3].clone(), args[4].clone(), args[5].clone()])),
        args[3].clone(),
        args[4].clone(),
        b([&parts[6][..], &parts[7], &parts[9]].concat()),
    ]);
    let signature = "wide(bytes,bytes,bytes,string,uint8,bytes,bytes,bytes,uint256,bytes)";
    for profile in Profile::ALL {
        let mut world = World::new(profile.to_string());
        let env = world.create(&barchan("env.barchan", profile).creation, &[], 0).unwrap();
        assert_eq!(hex::encode(world.read(&env, signature, &args)), hex::encode(&want), "{profile}");
    }
}

/// Revert data of each shape: `Error`, `Panic`, custom and none of them.
fn failures() -> Vec<Vec<u8>> {
    let reason = data("Error(string)", &[b("a reason")]);
    let offset = |v: BigUint| [&reason[..4], &to_word(&v), &reason[36..]].concat();
    let length = |v: BigUint| [&reason[..36], &to_word(&v), &reason[68..]].concat();
    let panic = data("Panic(uint256)", &[w(0x11)]);
    vec![
        vec![],
        vec![1],
        vec![1, 2, 3],
        reason[..3].to_vec(),
        reason[..4].to_vec(),
        reason[..36].to_vec(),
        reason[..67].to_vec(),
        data("Error(string)", &[b("")]),
        data("Error(string)", &[b(pattern(100))]),
        reason.clone(),
        [reason.clone(), vec![7; 9]].concat(),
        // The bytes are all there, and only the padding is not.
        reason[..76].to_vec(),
        reason[..75].to_vec(),
        offset(big(0)),
        offset(big(1)),
        offset(big(33)),
        offset(big(64)),
        offset(big(65)),
        offset(big(1) << 64u32),
        offset(int(-1)),
        offset(int(-32)),
        length(big(32)),
        length(big(33)),
        length(big(1) << 64u32),
        length(int(-1)),
        panic.clone(),
        panic[..35].to_vec(),
        panic[..4].to_vec(),
        [panic.clone(), vec![1; 7]].concat(),
        data("Panic(uint256)", &[A::W(int(-1))]),
        data("Custom(uint256,string)", &[w(1), b("two")]),
        data("Error(uint256)", &[w(1)]),
    ]
}

/// Replies: exact, longer, shorter and not canonical.
fn replies() -> Vec<Vec<u8>> {
    let pair = encoded(&[w(5), b(pattern(40))]);
    let mut out = vec![
        vec![],
        encoded(&[w(5)]),
        encoded(&[w(255)]),
        encoded(&[w(256)]),
        encoded(&[A::W(int(-1))]),
        encoded(&[w(5)])[..31].to_vec(),
        encoded(&[w(1), w(0xbeef), A::W(big(0xabcdef) << 232u32)]),
        encoded(&[w(1), w(0xbeef), A::W((big(0xabcdef) << 232u32) + 1u8)]),
        encoded(&[w(2), w(0xbeef), A::W(big(0xabcdef) << 232u32)]),
        encoded(&[w(1), A::W(big(1) << 160u32), A::W(big(0xabcdef) << 232u32)]),
        encoded(&[w(1), w(0xbeef), w(0)])[..95].to_vec(),
        pair.clone(),
        [pair.clone(), vec![3; 33]].concat(),
        pair[..pair.len() - 24].to_vec(),
        pair[..pair.len() - 25].to_vec(),
        encoded(&[b("text")]),
        encoded(&[b(pattern(65))]),
    ];
    for offset in [0, 32, 63, 65, 96, 128, 200].map(big).into_iter().chain([int(-1), int(-64), big(1) << 64u32]) {
        out.push([&pair[..32], &to_word(&offset), &pair[64..]].concat());
    }
    out
}

const EMPTY: &str = "0x000000000000000000000000000000000000dead";
const CALL: &str = "(address,uint256,bytes)";

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn typed_calls_match() {
    let sides = sides(|p| barchan("calls.barchan", p), |p| solidity("calls.sol", "Calls", p));
    let peer = solidity("peer.sol", "Peer", Profile::Default).creation;
    compare(&sides, |world, code: &Compiled| {
        let calls = world.create(&code.creation, &[], 1000).unwrap();
        let peer = world.create(&peer, &[], 0).unwrap();
        let functions = ["word", "pair", "pair_length", "three", "none", "look", "look_none", "text", "ignored"];
        let mut good = 0;
        for f in functions {
            let signature = format!("{f}{CALL}");
            for raw in replies() {
                good += usize::from(world.raw(&calls, &data(&signature, &[at(&peer), w(0), b(raw)]), 0));
            }
            for raw in failures() {
                world.bad(&calls, &signature, &[at(&peer), w(1), b(raw)], 0);
            }
            // Not 7, which answers with the gas it has left.
            for how in [2, 3, 4, 5, 6, 8, 9] {
                world.raw(&calls, &data(&signature, &[at(&peer), w(how), b(encoded(&[w(1), b("x")]))]), 0);
            }
            for to in [EMPTY, "0x0000000000000000000000000000000000000004"] {
                // The second one echoes its input.
                world.raw(&calls, &data(&signature, &[at(to), w(0), b("")]), 0);
            }
            world.bad(&calls, &signature, &[A::W(big(1) << 160u32), w(0), b("")], 0);
        }
        assert!((100..200).contains(&good), "{good}");
        world.bad(&calls, &format!("none{CALL}"), &[at(EMPTY), w(0), b("")], 0);
        world.good(&calls, &format!("none{CALL}"), &[at(&peer), w(2), b("")], 5);
        world.good(&calls, &format!("pair{CALL}"), &[at(&peer), w(8), b("abc")], 6);
        // Gas and value in either order. The second needs more than the contract has.
        for (v, gas) in [(3, 30000), (0, 40000), (10_000, 40000), (3, 100), (0, 100)] {
            world.raw(&calls, &data("sends(address,uint256,uint256,uint256)", &[at(&peer), w(7), w(v), w(gas)]), 0);
        }
        world.state(&calls, &[]);
        world.state(&peer, &[]);
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn low_level_calls_match() {
    let sides = sides(|p| barchan("calls.barchan", p), |p| solidity("calls.sol", "Calls", p));
    let [peer, logic] = ["Peer", "Logic"].map(|name| solidity("peer.sol", name, Profile::Default).creation);
    compare(&sides, |world, code: &Compiled| {
        let calls = world.create(&code.creation, &[], 1000).unwrap();
        let (peer, logic) = (world.create(&peer, &[], 0).unwrap(), world.create(&logic, &[], 0).unwrap());
        let ask = |how: usize, raw: &[u8]| data("none(uint256,bytes)", &[w(how), b(raw)]);
        for how in [0, 1, 2, 3, 4, 5, 6, 8] {
            for raw in [&b""[..], b"abc", &pattern(33), &pattern(64)] {
                for v in [0, 1, 5000] {
                    world.good(&calls, "low(address,bytes,uint256)", &[at(&peer), b(ask(how, raw)), w(v)], 0);
                }
                world.good(&calls, "low_static(address,bytes)", &[at(&peer), b(ask(how, raw))], 0);
                world.good(&calls, "low_all(address,bytes)", &[at(&peer), b(ask(how, raw))], 0);
                world.state(&calls, &[]);
            }
        }
        for raw in [&b""[..], b"abc"] {
            world.good(&calls, "low(address,bytes,uint256)", &[at(EMPTY), b(raw), w(2)], 0);
            world.good(&calls, "low_static(address,bytes)", &[at(EMPTY), b(raw)], 0);
            world.good(&calls, "low_delegate(address,bytes)", &[at(EMPTY), b(raw)], 3);
        }
        for fail in [0, 1] {
            let write = data("write(uint256,bool)", &[w(42 + fail), w(fail)]);
            world.good(&calls, "low_delegate(address,bytes)", &[at(&logic), b(write)], 9);
            world.state(&calls, &[]);
            world.state(&logic, &[]);
        }
        for (to, v) in [(&peer, 0), (&peer, 9), (&peer, 13), (&peer, 900), (&calls, 5)] {
            world.good(&calls, "balances(address,uint256)", &[at(to), w(v)], 0);
        }
        world.state(&peer, &[]);
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn caught_failures_match() {
    let sides = sides(|p| barchan("calls.barchan", p), |p| solidity("calls.sol", "Calls", p));
    let peer = solidity("peer.sol", "Peer", Profile::Default).creation;
    compare(&sides, |world, code: &Compiled| {
        let calls = world.create(&code.creation, &[], 1000).unwrap();
        let peer = world.create(&peer, &[], 0).unwrap();
        let functions = [
            "attempt",
            "attempt_error",
            "attempt_panic",
            "attempt_any",
            "attempt_data",
            "attempt_view",
            "attempt_once",
            "attempt_inside",
        ];
        for f in functions {
            let signature = format!("{f}{CALL}");
            for how in [1, 3] {
                for raw in failures() {
                    world.raw(&calls, &data(&signature, &[at(&peer), w(how), b(raw)]), 0);
                }
            }
            for raw in replies() {
                world.raw(&calls, &data(&signature, &[at(&peer), w(0), b(raw)]), 0);
            }
            // Not 7, which answers with the gas it has left.
            for how in [2, 3, 4, 5, 6, 8, 9] {
                world.raw(&calls, &data(&signature, &[at(&peer), w(how), b(encoded(&[w(1), b("x")]))]), 0);
            }
            // A target without code and a bad reply are the caller's own failures.
            world.raw(&calls, &data(&signature, &[at(EMPTY), w(0), b("")]), 0);
            world.state(&calls, &[]);
            world.state(&peer, &[]);
        }
        world.bad(&calls, &format!("attempt{CALL}"), &[at(EMPTY), w(0), b("")], 0);
        world.bad(&calls, &format!("attempt_data{CALL}"), &[at(EMPTY), w(0), b("")], 0);
        world.bad(&calls, &format!("attempt{CALL}"), &[at(&peer), w(0), b(encoded(&[w(256)]))], 0);
        world.good(&calls, &format!("attempt{CALL}"), &[at(&peer), w(1), b(encoded(&[w(256)]))], 4);
        for raw in replies().into_iter().chain(failures()) {
            world.raw(&calls, &data("attempt_loop(address,bytes)", &[at(&peer), b(raw)]), 0);
        }
        for raw in failures() {
            world.bad(&calls, "wraps(address,bytes)", &[at(&peer), b(raw)], 0);
        }
        world.good(&calls, "self_try()", &[], 0);
        world.state(&calls, &[]);
        for how in 0..10 {
            for who in [&b""[..], b"someone", &pattern(65)] {
                let ends = if how == 9 { World::good } else { World::bad };
                ends(world, &calls, "errors(uint256,string)", &[w(how), b(who)], 0);
            }
        }
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_callback_sees_every_write_and_a_revert_undoes_it() {
    let sides = sides(|p| barchan("calls.barchan", p), |p| solidity("calls.sol", "Calls", p));
    let peer = solidity("peer.sol", "Peer", Profile::Default).creation;
    compare(&sides, |world, code: &Compiled| {
        let calls = world.create(&code.creation, &[], 1000).unwrap();
        let peer = world.create(&peer, &[], 0).unwrap();
        let far = keccak256(b"a chosen slot");
        let extra = [far, entry(1, &calls), entry(1, &peer)];
        // From 5: 5 + 11 * 1000 + 11, then 23 + 23, and so on by hand.
        let seen: Vec<BigUint> =
            world.read(&calls, "caches(address)", &[at(&peer)]).chunks(32).map(BigUint::from_bytes_be).collect();
        assert_eq!(seen, [11016, 46, 186, 187, 374].map(big), "{}", world.name);
        world.good(&calls, "caches(address)", &[at(&peer)], 0);
        world.state(&calls, &extra);
        world.state(&peer, &[]);
        world.good(&calls, "caches_key(address)", &[at(&peer)], 0);
        world.state(&calls, &extra);
        world.good(&calls, "self_call(uint256)", &[w(9)], 0);
        world.good(&calls, "chosen(uint256)", &[w(4)], 0);
        assert_eq!(world.node.storage_word(&calls, &far).unwrap(), to_word(&big(13)), "{}", world.name);
        world.state(&calls, &extra);
        // The transfer of 14 calls back, which refuses once the counter is high.
        for (v, fail) in [(3, 0), (3, 1), (13, 0), (14, 0), (14, 1), (600, 0), (3, 0)] {
            world.raw(&calls, &data("undone(address,uint256,bool)", &[at(&peer), w(v), w(fail)]), 0);
            world.state(&calls, &extra);
            world.state(&peer, &[]);
        }
        let ask = data("undone(address,uint256,bool)", &[at(&peer), w(1), w(0)]);
        world.good(&calls, &format!("none{CALL}"), &[at(&peer), w(13), b(ask)], 0);
        world.state(&calls, &extra);
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn large_functions_keep_their_values() {
    let sides = sides(|p| barchan("calls.barchan", p), |p| solidity("calls.sol", "Calls", p));
    let peer = solidity("peer.sol", "Peer", Profile::Default).creation;
    compare(&sides, |world, code: &Compiled| {
        let calls = world.create(&code.creation, &[], 1000).unwrap();
        let peer = world.create(&peer, &[], 0).unwrap();
        for (len, x) in [(0, 0), (3, 1), (32, 2), (33, 8), (64, 1000)] {
            world.good(&calls, "large(address,bytes,uint256)", &[at(&peer), b(pattern(len)), w(x)], 7);
            world.state(&calls, &[]);
        }
        for depth in 0..5 {
            for len in [0, 5, 32] {
                world.good(&calls, "walks(address,bytes,uint256)", &[at(&peer), b(pattern(len)), w(depth)], 0);
            }
        }
    });
}

/// Every shape in which a program passes calldata or a reply on, and those where another call or a second use comes
/// between, so that the bytes must have been kept.
const FORWARDS: &str = "contract Forwards {
    storage target: address;
    storage count: uint256;
    constructor(to: address) { target = to; }
    fn first(a: bytes, b: bytes) external -> uint256 {
        let (ok, reply) = target.call(a);
        if !ok { revert(reply); }
        let (_, later) = target.call(b);
        count += later.length;
        return count;
    }
    fn between(a: bytes, b: bytes) external -> uint256 {
        let (ok, reply) = target.call(a);
        let (also, later) = target.call(b);
        if !ok { revert(reply); }
        if !also { revert(later); }
        return 7;
    }
    // Few enough words for the stack, where `between` keeps its own in memory.
    fn replaced(a: bytes) external -> uint256 {
        let (ok, reply) = target.call(a);
        let (_, _) = target.call(\"x\");
        if !ok { revert(reply); }
        return 8;
    }
    fn many(a: bytes, b: bytes) external -> uint256 {
        for i in 0..3 {
            let (ok, reply) = target.call(i < 2 ? a : b);
            count += 1;
            if !ok { revert(reply); }
        }
        return count;
    }
    fn both(a: bytes, b: bytes) external -> (bool, bytes) { return target.call(a.length == 0 ? b : a); }
    fn twice() external -> (bytes, bytes) {
        let input = msg.data;
        let (_, one) = target.call(input);
        let (_, two) = target.call(input);
        return (one, two);
    }
    fn once() external -> uint256 {
        let input = msg.data;
        count += 1;
        let (ok, reply) = target.call(input);
        if ok { revert(reply); }
        return 9;
    }
    fallback(input: bytes) external payable -> bytes {
        if input.length % 2 == 1 {
            let kept = msg.data;
            let (_, reply) = target.call(kept);
            count += 1;
            return reply;
        }
        let (ok, reply) = target.call{value: msg.value}(input);
        if !ok { revert(reply); }
        return reply;
    }
}";

const FORWARDS_SOLIDITY: &str = "contract Forwards {
    address target;
    uint256 count;
    constructor(address to) { target = to; }
    function first(bytes calldata a, bytes calldata b) external returns (uint256) {
        (bool ok, bytes memory reply) = target.call(a);
        if (!ok) stop(reply);
        (, bytes memory later) = target.call(b);
        count += later.length;
        return count;
    }
    function between(bytes calldata a, bytes calldata b) external returns (uint256) {
        (bool ok, bytes memory reply) = target.call(a);
        (bool also, bytes memory later) = target.call(b);
        if (!ok) stop(reply);
        if (!also) stop(later);
        return 7;
    }
    function replaced(bytes calldata a) external returns (uint256) {
        (bool ok, bytes memory reply) = target.call(a);
        target.call(\"x\");
        if (!ok) stop(reply);
        return 8;
    }
    function many(bytes calldata a, bytes calldata b) external returns (uint256) {
        for (uint256 i = 0; i < 3; i++) {
            (bool ok, bytes memory reply) = target.call(i < 2 ? a : b);
            count += 1;
            if (!ok) stop(reply);
        }
        return count;
    }
    function both(bytes calldata a, bytes calldata b) external returns (bool, bytes memory) {
        return target.call(a.length == 0 ? b : a);
    }
    function twice() external returns (bytes memory one, bytes memory two) {
        (, one) = target.call(msg.data);
        (, two) = target.call(msg.data);
    }
    function once() external returns (uint256) {
        count += 1;
        (bool ok, bytes memory reply) = target.call(msg.data);
        if (ok) stop(reply);
        return 9;
    }
    fallback(bytes calldata input) external payable returns (bytes memory) {
        if (input.length % 2 == 1) {
            (, bytes memory kept) = target.call(input);
            count += 1;
            return kept;
        }
        (bool ok, bytes memory reply) = target.call{value: msg.value}(input);
        if (!ok) stop(reply);
        return reply;
    }
    function stop(bytes memory data) private pure { assembly { revert(add(data, 32), mload(data)) } }
}";

/// Answers with its value, a counter and the calldata, and fails when the last byte is 0xff.
const ECHO: &str = "contract Echo {
    uint256 seen;
    fallback(bytes calldata input) external payable returns (bytes memory out) {
        seen++;
        out = abi.encodePacked(uint8(seen), uint8(msg.value), input);
        if (input.length != 0 && input[input.length - 1] == 0xff) {
            assembly { revert(add(out, 32), mload(out)) }
        }
    }
}";

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn forwarded_bytes_are_those_of_the_right_call() {
    let sides = sides(
        |p| barchan_text(&[("forwards.barchan", FORWARDS)], p),
        |p| solidity_text(FORWARDS_SOLIDITY, "Forwards", p),
    );
    let echo = solidity_text(ECHO, "Echo", Profile::Default).creation;
    let inputs: Vec<Vec<u8>> = [0, 1, 2, 5, 31, 32, 33, 64, 200]
        .into_iter()
        .flat_map(|len| {
            let good = pattern(len);
            let mut bad = good.clone();
            bad.extend([0, 0xff]);
            [good, bad]
        })
        .collect();
    compare(&sides, |world, code: &Compiled| {
        let echo = world.create(&echo, &[], 0).unwrap();
        let forwards = world.create(&code.creation, &[at(&echo)], 0).unwrap();
        for (i, input) in inputs.iter().enumerate() {
            let other = &inputs[(7 * i + 3) % inputs.len()];
            for function in ["first", "between", "many", "both"] {
                world.raw(&forwards, &data(&format!("{function}(bytes,bytes)"), &[b(input), b(other)]), 0);
            }
            world.raw(&forwards, &data("replaced(bytes)", &[b(input)]), 0);
            for function in ["twice()", "once()"] {
                world.raw(&forwards, &[data(function, &[]), input.clone()].concat(), 0);
            }
            for value in [0, 3] {
                world.raw(&forwards, input, value);
                world.raw(&forwards, &[&[0xab; 4][..], input].concat(), value);
            }
            world.state(&forwards, &[]);
            world.state(&echo, &[]);
        }
    });
}

/// Each number of functions finds every one of them, and no selector beside one finds any.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn every_selector_finds_its_own_function() {
    parallel(17, |count| {
        for (profile, fallback) in
            Profile::ALL.into_iter().flat_map(|p| [(p, ""), (p, "fallback() external { stop(); }")])
        {
            let functions: String =
                (0..count).map(|i| format!("fn f{i}() external pure -> uint256 {{ return {i}; }}\n")).collect();
            let source = format!("fn stop() pure {{ revert(\"none\"); }}\ncontract Many {{ {functions} {fallback} }}");
            let world = World::new(format!("{profile}: {count}"));
            let code = barchan_text(&[("m.barchan", &source)], profile);
            let (at, _) = world.node.deploy(&code.creation).unwrap();
            let known: Vec<u32> = (0..count).map(|i| u32::from_be_bytes(selector(&format!("f{i}()")))).collect();
            let missing = if fallback.is_empty() { vec![] } else { data("Error(string)", &[b("none")]) };
            let near = known.iter().flat_map(|id| [id.wrapping_sub(1), *id, id.wrapping_add(1)]);
            for id in near.chain([0, u32::MAX]) {
                let want = match known.iter().position(|k| *k == id) {
                    Some(i) => Outcome::Returned(to_word(&big(i)).to_vec()),
                    None => Outcome::Reverted(missing.clone()),
                };
                assert_eq!(world.node.call(&at, &id.to_be_bytes(), 0).unwrap(), want, "{}: {id:#010x}", world.name);
            }
        }
    });
}

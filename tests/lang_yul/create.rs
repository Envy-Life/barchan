//! What runs for each calldata and value, and how contracts come into being, compared with Solidity (`evm`).

use std::process::Command;

use barchan::codegen::abi::{keccak256, selector};
use barchan::lang::yul;
use barchan::tools::solc::{Compiled, Profile};
use barchan::word::to_word;

use crate::common::tools;
use crate::evm::{
    A, World, at, b, barchan, barchan_text, compare, data, encoded, number, pattern, sides, solidity, solidity_text,
    source, w,
};
use crate::lang_common::{check_files, parallel};
use crate::{big, generate, int};

/// A name whose selector ends in a zero byte, so that three bytes of calldata look like all four.
fn short_name() -> String {
    (0..).map(|i| format!("z{i}")).find(|n| selector(&format!("{n}()"))[3] == 0).unwrap()
}

/// The two spellings of a contract with this `receive`, `fallback` and set of entry points.
fn dispatchers() -> Vec<(String, String)> {
    let short = short_name();
    let entries = [
        (String::new(), String::new()),
        (
            format!(
                "fn plain(a: uint8, b: bytes) external -> uint256 {{ return a + b.length; }} fn {short}() external {{ emit Hit(1, 0, 0); }}"
            ),
            format!(
                "function plain(uint8 a, bytes calldata b) external returns (uint256) {{ return a + b.length; }} function {short}() external {{ emit Hit(1, 0, 0); }}"
            ),
        ),
        (
            format!(
                "fn plain(a: uint8, b: bytes) external view -> uint256 {{ return a + b.length; }} fn {short}() external payable {{ emit Hit(1, msg.value, 0); }}"
            ),
            format!(
                "function plain(uint8 a, bytes calldata b) external view returns (uint256) {{ return a + b.length; }} function {short}() external payable {{ emit Hit(1, msg.value, 0); }}"
            ),
        ),
    ];
    let receives = [
        ("", ""),
        (
            "receive() external payable { emit Hit(2, msg.value, 0); }",
            "receive() external payable { emit Hit(2, msg.value, 0); }",
        ),
    ];
    let fallbacks = [
        ("", ""),
        (
            "fallback() external { emit Hit(3, 0, msg.data.length); }",
            "fallback() external { emit Hit(3, 0, msg.data.length); }",
        ),
        (
            "fallback() external payable { emit Hit(4, msg.value, msg.data.length); }",
            "fallback() external payable { emit Hit(4, msg.value, msg.data.length); }",
        ),
        (
            "fallback(input: bytes) external -> bytes { emit Hit(5, 0, input.length); return input; }",
            "fallback(bytes calldata input) external returns (bytes memory) { emit Hit(5, 0, input.length); return input; }",
        ),
        (
            "fallback(input: bytes) external payable -> bytes { emit Hit(6, msg.value, input.length); return abi.encodePacked(msg.sig, input); }",
            "fallback(bytes calldata input) external payable returns (bytes memory) { emit Hit(6, msg.value, input.length); return abi.encodePacked(msg.sig, input); }",
        ),
    ];
    let mut out = vec![];
    for (i, entry) in entries.iter().enumerate() {
        for receive in &receives {
            for fallback in &fallbacks {
                // A contract with nothing to run is no contract.
                if i == 0 && receive.0.is_empty() && fallback.0.is_empty() {
                    continue;
                }
                out.push((
                    format!(
                        "contract C {{ event Hit(which: uint256, value: uint256, size: uint256); {} {} {} }}",
                        entry.0, receive.0, fallback.0
                    ),
                    format!(
                        "contract C {{ event Hit(uint256 which, uint256 value, uint256 size); {} {} {} }}",
                        entry.1, receive.1, fallback.1
                    ),
                ));
            }
        }
    }
    out
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn every_call_finds_the_right_code() {
    // Each part has its own nodes, so that they run side by side.
    let sources = dispatchers();
    let parts: Vec<_> = sources.chunks(sources.len().div_ceil(5)).collect();
    let done: usize = parallel(parts.len(), |i| dispatch(parts[i])).into_iter().sum();
    assert!((300..700).contains(&done), "{done}");
}

/// Sends every call to every contract of `sources` and gives the number that succeed on one node.
fn dispatch(sources: &[(String, String)]) -> usize {
    let counts = std::sync::Mutex::new(vec![]);
    let all = |build: &(dyn Fn(&(String, String)) -> Compiled + Sync)| parallel(sources.len(), |i| build(&sources[i]));
    let sides =
        sides(|p| all(&|s| barchan_text(&[("contract.barchan", &s.0)], p)), |p| all(&|s| solidity_text(&s.1, "C", p)));
    compare(&sides, |world, codes: &Vec<Compiled>| {
        let zero = selector(&format!("{}()", short_name()));
        let plain = data("plain(uint8,bytes)", &[w(9), b("hello")]);
        let dirty = data("plain(uint8,bytes)", &[w(256), b("hello")]);
        let calls: Vec<Vec<u8>> = vec![
            vec![],
            vec![0],
            zero[..3].to_vec(),
            zero.to_vec(),
            [&zero[..], &[1, 2, 3]].concat(),
            plain[..3].to_vec(),
            plain[..4].to_vec(),
            plain[..67].to_vec(),
            plain[..plain.len() - 27].to_vec(),
            plain[..plain.len() - 28].to_vec(),
            plain.clone(),
            dirty,
            vec![0, 0, 0, 0],
            vec![0xde, 0xad, 0xbe, 0xef, 1],
            pattern(77),
        ];
        let mut done = 0;
        for code in codes {
            let to = world.create(&code.creation, &[], 0).unwrap();
            assert!(world.create(&code.creation, &[], 1).is_none(), "{}: a constructor took value", world.name);
            for call in &calls {
                for value in [0, 1] {
                    done += usize::from(world.raw(&to, call, value));
                }
            }
        }
        counts.lock().unwrap().push(done);
    });
    let counts = counts.into_inner().unwrap();
    counts[0]
}

/// One child for both the constructor and the functions, which the creation code finds inside the runtime.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn both_codes_create_the_same_contract() {
    let child = "contract Leaf { storage x: uint256; constructor(v: uint256) { x = v; } fn get() external view -> uint256 { return x; } }";
    let root = "import { Leaf } from \"leaf.barchan\";
contract Tree layout packed {
    storage a: Leaf; storage b: Leaf; storage same: bool;
    constructor() { a = new Leaf(4); }
    fn grow(v: uint256) external -> uint256 {
        b = new Leaf(v);
        same = address(a).codehash == address(b).codehash;
        return a.get() * 100 + b.get() + (same ? 10000 : 0);
    }
}";
    let reference = "contract Leaf { uint256 x; constructor(uint256 v) { x = v; } function get() external view returns (uint256) { return x; } }
contract Tree {
    Leaf a; Leaf b; bool same;
    constructor() { a = new Leaf(4); }
    function grow(uint256 v) external returns (uint256) {
        b = new Leaf(v);
        same = address(a).codehash == address(b).codehash;
        return a.get() * 100 + b.get() + (same ? 10000 : 0);
    }
}";
    let sides = sides(
        |p| barchan_text(&[("contract.barchan", root), ("leaf.barchan", child)], p),
        |p| solidity_text(reference, "Tree", p),
    );
    compare(&sides, |world, code: &Compiled| {
        let tree = world.create(&code.creation, &[], 0).unwrap();
        assert_eq!(world.read(&tree, "grow(uint256)", &[w(7)]), to_word(&big(10407)), "{}", world.name);
        world.good(&tree, "grow(uint256)", &[w(8)], 0);
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn constructors_take_dynamic_arguments_and_value() {
    let sides = sides(|p| barchan("parent.barchan", p), |p| solidity("parent.sol", "Parent", p));
    compare(&sides, |world, code: &Compiled| {
        let args = [b("a name"), w(7), b(pattern(40))];
        for (len, v) in [(0, 0), (1, 1), (31, 10), (32, 11), (33, 0), (100, 0)] {
            let to = world.create(&code.creation, &[b(pattern(len)), w(len), b(pattern(100 - len))], v).unwrap();
            world.good(&to, "state()", &[], 0);
            world.state(&to, &[]);
        }
        // The contract that the constructor creates refuses.
        assert!(world.create(&code.creation, &[b("why"), w(200), b("")], 0).is_none());
        let good = encoded(&args);
        let put = |i: usize, v| [&good[..32 * i], &to_word(&v), &good[32 * i + 32..]].concat();
        let mut made = 0;
        for tail in [
            vec![],
            good[..95].to_vec(),
            good[..good.len() - 24].to_vec(),
            good[..good.len() - 25].to_vec(),
            [good.clone(), vec![1; 50]].concat(),
            put(0, big(0)),
            put(0, big(33)),
            put(0, int(-1)),
            put(0, big(1) << 64u32),
            put(1, big(256)),
            put(2, int(-32)),
            put(3, big(200)),
            put(3, int(-1)),
        ] {
            made += usize::from(world.create_raw(&[&code.creation[..], &tail].concat(), 0).is_some());
        }
        assert!((3..7).contains(&made), "{made}");
    });
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn created_contracts_match() {
    let sides = sides(|p| barchan("parent.barchan", p), |p| solidity("parent.sol", "Parent", p));
    compare(&sides, |world, code: &Compiled| {
        let parent = world.create(&code.creation, &[b("p"), w(1), b("")], 100).unwrap();
        for how in 0..7 {
            for (len, v) in [(0, 0), (40, 3), (32, 100_000)] {
                let call = data("make(string,uint256,uint256)", &[b(pattern(len)), w(how), w(v)]);
                let done = world.raw(&parent, &call, 5);
                assert_eq!(done, (how == 0 || how == 6) && v < 100, "{}: {how} {v}", world.name);
                world.state(&parent, &[]);
                world.raw(&parent, &data("info()", &[]), 0);
                world.good(&parent, "attempt(string,uint256,uint256)", &[b(pattern(len)), w(how), w(v)], 0);
                world.state(&parent, &[]);
                world.good(&parent, "info()", &[], 0);
            }
            world.good(&parent, "attempt_twice(uint256)", &[w(how)], 0);
            world.state(&parent, &[]);
        }
    });
}

/// The addresses of `CREATE2` depend on each build's own code, so nothing here comes from Solidity. The expected ones
/// follow EIP-1014 from the code of the child as its own build gives it.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_salt_and_the_code_give_the_address() {
    for profile in Profile::ALL {
        let mut world = World::new(profile.to_string());
        let code = barchan("parent.barchan", profile);
        let child = barchan("child.barchan", profile);
        let parent = world.create(&code.creation, &[b("p"), w(1), b("")], 1000).unwrap();
        // solc does not name the runtime of a contract whose constructor creates another one (`solc::compile`).
        let installed = world.rpc("eth_getCode", serde_json::json!([parent, "latest"]));
        assert_eq!(installed.as_str().unwrap(), format!("0x{}", hex::encode(&code.runtime)), "{profile}");
        let from = world.rpc("eth_accounts", serde_json::json!([]))[0].as_str().unwrap().to_owned();

        let signature = "salted(bytes32,string,uint256,uint256)";
        let mut seen = std::collections::BTreeSet::new();
        for (salt, text, v) in [(1usize, "a", 0), (1, "b", 5), (2, "a", 0), (usize::MAX, "", 1)] {
            let args = [w(salt), b(text), w(0), w(v)];
            let whole = [child.creation.clone(), encoded(&[at(&from), b(text), w(0)])].concat();
            let this = &to_word(&number(&parent))[12..];
            let hash = keccak256(&[&[0xff], this, &to_word(&big(salt)), &keccak256(&whole)].concat());
            let expected = format!("0x{}", hex::encode(&hash[12..]));
            assert!(seen.insert(expected.clone()));
            let reply = world.read(&parent, signature, &args);
            let words: Vec<&[u8]> = reply.chunks(32).collect();
            assert_eq!(words[0], to_word(&number(&expected)), "{profile}: the address");
            assert_eq!(words[1], words[0], "{profile}: the program's own prediction");
            assert_eq!(words[2], keccak256(&child.creation), "{profile}: the creation code");
            assert_eq!(words[3], keccak256(&child.runtime), "{profile}: the installed code");
            world.good(&parent, signature, &args, 0);
            let info = world.read(&expected, "info()", &[]);
            let want = encoded(&[
                at(&from),
                A::W(num_bigint::BigUint::from_bytes_be(&keccak256(text.as_bytes()))),
                w(v),
                at(&from),
                w(1),
            ]);
            assert_eq!(hex::encode(info), hex::encode(want), "{profile}");
            // The same again has no address to go to. Its failure has no data.
            world.bad(&parent, signature, &args, 0);
            let again = world.read(&parent, "salted_or_not(bytes32,string,uint256)", &[w(salt), b(text), w(0)]);
            let fresh = encoded(&[w(3), b("")]);
            assert_eq!(hex::encode(again), hex::encode(fresh), "{profile}");
        }
        let refused = world.read(&parent, "salted_or_not(bytes32,string,uint256)", &[w(3), b("x"), w(1)]);
        assert_eq!(refused, encoded(&[w(2), b("no child")]), "{profile}");
        let refused = world.read(&parent, "salted_or_not(bytes32,string,uint256)", &[w(3), b("x"), w(2)]);
        assert_eq!(refused, encoded(&[w(3), b(data("Refused(uint256,string)", &[w(7), b("x")]))]), "{profile}");
    }
}

/// Each code holds the contracts that it creates. One that both create is only in the runtime.
#[test]
fn a_created_contract_is_one_object_inside_its_creator() {
    let leaf = |name: &str| format!("contract {name} {{ storage x: uint256; constructor(v: uint256) {{ x = v; }} }}");
    let root =
        "import { First } from \"a.barchan\"; import { Both } from \"b.barchan\"; import { Later } from \"c.barchan\";
contract C {
    storage a: First; storage b: Both; storage c: Later;
    constructor() { a = new First(1); b = new Both(2); }
    fn f() external { b = new Both(3); }
    fn g() external payable { c = new Later(4); }
}";
    let files = [
        ("contract.barchan", root),
        ("a.barchan", &leaf("First")),
        ("b.barchan", &leaf("Both")),
        ("c.barchan", &leaf("Later")),
    ];
    let text = yul::generate(&check_files(&files).unwrap(), None, Profile::Default).unwrap();
    let (creation, runtime) = text.split_once("    object \"Runtime\" {").unwrap();
    // The runtime ends where the objects of the creation code start.
    let (runtime, after) = runtime.split_once("\n    }\n").unwrap();
    for (name, in_runtime, in_creation) in [("First", 0, 1), ("Both", 1, 0), ("Later", 1, 0)] {
        let objects =
            |part: &str| part.lines().filter(|l| l.trim_start().starts_with("object ") && l.contains(name)).count();
        assert_eq!((objects(runtime), objects(after)), (in_runtime, in_creation), "{name}\n{text}");
    }
    assert!(creation.contains("\"Runtime.") && !runtime.contains("\"Runtime."), "{text}");
}

/// Value is checked once for all functions, unless some function may take it.
#[test]
fn value_is_rejected_where_it_is_not_accepted() {
    let checks = |f: &str| {
        let text = generate(
            &format!("contract C {{ fn f() external {f} {{ }} fn g() external {{ }} fn h() external {{ }} }}"),
            None,
        );
        let runtime = text.split_once("object \"Runtime\"").unwrap().1;
        runtime.matches("if callvalue()").count()
    };
    assert_eq!((checks(""), checks("payable")), (1, 2));
}

/// solc leaves out the runtime of a contract whose constructor creates another. The commands that need it still work.
#[test]
#[ignore = "needs the pinned solc"]
fn a_constructor_that_creates_builds_and_exports() {
    let (solc, _) = tools();
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("parent");
    std::fs::create_dir(&project).unwrap();
    for file in ["child.barchan", "grand.barchan", "once.barchan"] {
        std::fs::copy(source(file), project.join(file)).unwrap();
    }
    std::fs::copy(source("parent.barchan"), project.join("contract.barchan")).unwrap();
    let run = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_barchan"));
        let out = command.args(args).env("BARCHAN_SOLC", &solc).current_dir(&project).output().unwrap();
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    };
    for profile in Profile::ALL {
        let profile_name = profile.to_string();
        run(&["build", ".", "--profile", &profile_name, "--out", &profile_name]);
        // This fails if the code with maps is not the published code.
        run(&["foundry-artifact", &format!("{profile_name}/parent"), "--out", "artifact.json"]);
        let artifact: serde_json::Value =
            serde_json::from_slice(&std::fs::read(project.join("artifact.json")).unwrap()).unwrap();
        let want = format!("0x{}", hex::encode(barchan("parent.barchan", profile).runtime));
        assert_eq!(artifact["deployedBytecode"]["object"], want.as_str(), "{profile}");
    }
}

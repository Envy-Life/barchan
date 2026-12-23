//! Compares what the checker accepts with solc 0.8.30, for conversions, operators, literals and inheritance.
//!
//! Each run of solc compiles many small sources. Where the languages differ, the expectation names the rule of
//! `docs/language.md` that says so.

use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;

use serde_json::{Value, json};

use crate::lang_common::{Rng, checked};

/// How many sources one run of solc compiles.
const BATCH: usize = 200;

const TYPES: [&str; 23] = [
    "uint8", "uint16", "uint24", "uint32", "uint128", "uint160", "uint248", "uint256", "int8", "int16", "int128",
    "int160", "int256", "bool", "address", "bytes1", "bytes2", "bytes4", "bytes16", "bytes20", "bytes32", "E", "F",
];

fn compiler(sources: &BTreeMap<usize, String>) -> Value {
    let solc = std::env::var("BARCHAN_SOLC").expect("BARCHAN_SOLC names solc 0.8.30");
    let contents: BTreeMap<String, Value> =
        sources.iter().map(|(i, text)| (i.to_string(), json!({ "content": text }))).collect();
    let settings = json!({ "outputSelection": { "*": { "": ["ast"] } } });
    let input = json!({ "language": "Solidity", "sources": contents, "settings": settings });
    let mut child =
        Command::new(solc).arg("--standard-json").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(input.to_string().as_bytes()).unwrap();
    serde_json::from_slice(&child.wait_with_output().unwrap().stdout).unwrap()
}

/// Solc's syntax tree of each source that it accepts, by index.
pub(super) fn accepted(sources: &[String]) -> BTreeMap<usize, Value> {
    let numbered: Vec<(usize, String)> = sources.iter().cloned().enumerate().collect();
    let batches: Mutex<Vec<_>> = Mutex::new(numbered.chunks(BATCH).collect());
    let trees = Mutex::new(BTreeMap::new());
    thread::scope(|scope| {
        for _ in 0..thread::available_parallelism().map_or(4, |n| n.get().min(16)) {
            scope.spawn(|| {
                loop {
                    let Some(batch) = batches.lock().unwrap().pop() else { return };
                    let found = accepted_batch(batch.iter().cloned().collect());
                    trees.lock().unwrap().extend(found);
                }
            });
        }
    });
    trees.into_inner().unwrap()
}

/// solc stops after 256 errors, and after the first phase with an error. So this removes the refused sources and
/// repeats until none is left.
fn accepted_batch(mut left: BTreeMap<usize, String>) -> Vec<(usize, Value)> {
    while !left.is_empty() {
        let output = compiler(&left);
        let errors = output["errors"].as_array().map_or(&[][..], Vec::as_slice);
        let mut found = 0;
        for error in errors.iter().filter(|e| e["severity"] == "error") {
            // The error that the limit was reached has no source.
            if let Some(file) = error["sourceLocation"]["file"].as_str() {
                left.remove(&file.parse().unwrap());
                found += 1;
            } else {
                assert!(error["message"].as_str().unwrap().contains("256 errors"), "{error}");
            }
        }
        if found == 0 {
            return left.into_keys().map(|i| (i, output["sources"][i.to_string()]["ast"].clone())).collect();
        }
    }
    vec![]
}

/// One function with the parameters `x` and `y`, in both languages.
struct Pair {
    what: String,
    solidity: String,
    barchan: String,
    /// Set where the page says that Barchan refuses or accepts what solc does not.
    differs: bool,
}

fn compare(pairs: &[Pair], least_accepted: usize) {
    let enums = "enum E { A, B } enum F { A, B }";
    let solidity: Vec<String> = pairs.iter().map(|p| format!("{enums} {}", p.solidity)).collect();
    let theirs = accepted(&solidity);
    let mut accepted = 0;
    let mut wrong = vec![];
    for (i, pair) in pairs.iter().enumerate() {
        let source = format!("{enums} {} contract C {{ }}", pair.barchan);
        let ours = checked(&source);
        accepted += usize::from(ours.is_ok());
        let differs = ours.is_ok() != theirs.contains_key(&i);
        if differs && pair.differs {
            let who = if ours.is_ok() { "only Barchan" } else { "only solc" };
            println!("expected difference: {who} accepts {}", pair.what);
        }
        if differs != pair.differs {
            wrong.push(format!("{}: {}", pair.what, ours.map_or_else(|e| e, |_| "accepted".to_owned())));
        }
    }
    assert!(wrong.is_empty(), "{} of {} differ:\n{}", wrong.len(), pairs.len(), wrong.join("\n"));
    assert!(accepted >= least_accepted && accepted < pairs.len(), "{accepted} of {} accepted", pairs.len());
    println!("{} cases, {accepted} accepted", pairs.len());
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn conversions_match_solc() {
    let mut pairs = vec![];
    for from in TYPES {
        for to in TYPES {
            for (kind, value) in [("implicit", "x".to_owned()), ("explicit", format!("{to}(x)"))] {
                pairs.push(Pair {
                    what: format!("{kind} {from} to {to}"),
                    solidity: format!("function f({from} x) pure returns ({to}) {{ return {value}; }}"),
                    barchan: format!("fn f(x: {from}) pure -> {to} {{ return {value}; }}"),
                    // Only an unsigned integer converts to an enum.
                    differs: kind == "explicit" && from.starts_with("int") && ["E", "F"].contains(&to),
                });
            }
        }
    }
    compare(&pairs, 200);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn operators_match_solc() {
    let checked = ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "<", "<=", ">", ">=", "==", "!=", "&&", "||"];
    let wrapping = [("+", "+%"), ("-", "-%"), ("*", "*%"), ("/", "/%")];
    let mut pairs = vec![];
    for a in TYPES {
        for b in TYPES {
            let checked = checked.iter().map(|op| (*op, *op, false));
            for (theirs, ours, unchecked) in checked.chain(wrapping.iter().map(|(t, o)| (*t, *o, true))) {
                let block = if unchecked { "unchecked " } else { "" };
                pairs.push(Pair {
                    what: format!("{a} {ours} {b}"),
                    solidity: format!("function f({a} x, {b} y) pure {{ {block}{{ x {theirs} y; }} }}"),
                    barchan: format!("fn f(x: {a}, y: {b}) pure {{ let z = x {ours} y; }}"),
                    differs: false,
                });
            }
            for op in ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"] {
                pairs.push(Pair {
                    what: format!("{a} {op}= {b}"),
                    solidity: format!("function f({a} x, {b} y) pure {{ x {op}= y; }}"),
                    barchan: format!("fn f(mut x: {a}, y: {b}) pure {{ x {op}= y; }}"),
                    differs: false,
                });
            }
        }
        for (theirs, ours) in [("-", "-"), ("-", "-%"), ("~", "~"), ("!", "!")] {
            pairs.push(Pair {
                what: format!("{ours}{a}"),
                solidity: format!("function f({a} x) pure {{ {theirs}x; }}"),
                barchan: format!("fn f(x: {a}) pure {{ let z = {ours}x; }}"),
                differs: false,
            });
        }
    }
    compare(&pairs, 2000);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn literals_match_solc() {
    let hex40 = "0x0000000000000000000000000000000000000001";
    let hex64 = format!("0x{}1", "0".repeat(63));
    let literals = [
        "0",
        "0x0",
        "1",
        "127",
        "128",
        "255",
        "256",
        "65535",
        "65536",
        "-1",
        "-128",
        "-129",
        "0x12",
        "0x0012",
        "0x1234",
        "0x00000001",
        "0x123456789",
        hex40,
        &hex64,
        "255 + 1",
        "300 - 45",
        "7 / 2",
        "6 / 2",
        "1 / 0",
        "5 % 3",
        "-5 % 3",
        "1 << 8",
        "1 << 7",
        "-3 >> 1",
        "~0",
        "~5",
        "6 & 3",
        "6 ^ 3",
        "-(-128)",
        "2 * 128 - 1",
    ];
    let mut pairs = vec![];
    for literal in literals {
        for to in TYPES {
            for (kind, value) in [("implicit", literal.to_owned()), ("explicit", format!("{to}({literal})"))] {
                let integer = to.starts_with("uint") || to.starts_with("int");
                let zero = ["0", "0x0"].contains(&literal);
                pairs.push(Pair {
                    what: format!("{kind} {literal} as {to}"),
                    solidity: format!("function f() pure returns ({to}) {{ return {value}; }}"),
                    barchan: format!("fn f() pure -> {to} {{ return {value}; }}"),
                    // A hex literal of 40 digits is an integer or a `bytes20` here, and only an address in Solidity.
                    differs: literal == hex40
                        && match kind {
                            "implicit" => integer || to == "bytes20",
                            _ => integer && to != "uint160" || to.len() == 1,
                        }
                        // A `bytesN` takes a literal of 2N digits, so a bare zero needs a conversion.
                        || zero && kind == "implicit" && to.starts_with("bytes"),
                });
            }
        }
    }
    compare(&pairs, 300);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn enum_sizes_match_solc() {
    let sizes = [1, 2, 255, 256, 257, 300];
    let declare =
        |n: &usize| format!("enum Big {{ {} }}", (0..*n).map(|i| format!("V{i}")).collect::<Vec<_>>().join(", "));
    let theirs = accepted(&sizes.iter().map(declare).collect::<Vec<_>>());
    for (i, n) in sizes.iter().enumerate() {
        let ours = checked(&format!("{} contract C {{ }}", declare(n)));
        assert_eq!(ours.is_ok(), theirs.contains_key(&i), "{n} variants: {:?}", ours.err());
    }
    assert_eq!(theirs.into_keys().collect::<Vec<_>>(), [0, 1, 2, 3]);
}

/// At most `most` of `from`, in a random order.
fn some_of(random: &mut Rng, from: &[String], most: usize) -> Vec<String> {
    let mut left = from.to_vec();
    (0..random.below(most + 1).min(left.len())).map(|_| left.remove(random.below(left.len()))).collect()
}

/// A random hierarchy in Solidity and in Barchan. Each contract may define `f` and override it, rightly or not.
fn hierarchy(random: &mut Rng) -> (String, String) {
    let (mut solidity, mut barchan) = (String::new(), String::new());
    let mut names: Vec<String> = vec![];
    // For each contract, the declarations of `f` that a contract deriving from it would override.
    let mut inherited: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let count = 3 + random.below(4);
    for i in 0..count {
        let last = i == count - 1;
        let interface = !last && random.below(4) == 0;
        let name = if last { "Z".to_owned() } else { format!("{}{i}", if interface { "I" } else { "A" }) };
        let candidates: Vec<String> = names.iter().filter(|n| !interface || n.starts_with('I')).cloned().collect();
        let mut bases = some_of(random, &candidates, 3);
        // Declaration order is usually a valid order, and a random one usually is not.
        if random.below(4) > 0 {
            bases.sort_by_key(|b| names.iter().position(|n| n == b));
        }
        let mut overridden: Vec<String> = bases.iter().flat_map(|b| inherited[b].clone()).collect();
        overridden.sort();
        overridden.dedup();
        let is = if bases.is_empty() { String::new() } else { format!(" is {}", bases.join(", ")) };
        let kind = match (interface, last) {
            (true, _) => "interface",
            (_, true) => "contract",
            _ => "abstract contract",
        };
        let mut function = [String::new(), String::new()];
        if random.below(5) < 3 {
            let overrides = match (random.below(8), overridden.as_slice()) {
                (0, _) => String::new(),
                (1, _) => " override".to_owned(),
                (2, _) => match some_of(random, &names, 3) {
                    list if list.is_empty() => " override".to_owned(),
                    list => format!(" override({})", list.join(", ")),
                },
                (_, []) => String::new(),
                (_, [_]) => " override".to_owned(),
                (_, list) => format!(" override({})", list.join(", ")),
            };
            let virtual_ = if interface || random.below(12) == 0 { "" } else { " virtual" };
            let visibility = if interface { "external" } else { "public" };
            let body = if interface || !last && random.below(6) == 0 { ";" } else { " { }" };
            let rest = format!("f() {visibility}{virtual_}{overrides}{body}");
            function = [format!("function {rest}"), format!("fn {rest}")];
            overridden = vec![name.clone()];
        }
        inherited.insert(name.clone(), overridden);
        solidity += &format!("{kind} {name}{is} {{ {} }}\n", function[0]);
        barchan += &format!("{kind} {name}{is} {{ {} }}\n", function[1]);
        names.push(name);
    }
    (solidity, barchan)
}

/// The linearization of `Z` in solc's syntax tree, as names.
fn linearization(ast: &Value) -> Vec<String> {
    let contracts: Vec<&Value> =
        ast["nodes"].as_array().unwrap().iter().filter(|n| n["nodeType"] == "ContractDefinition").collect();
    let name = |id: &Value| {
        let contract = contracts.iter().find(|c| c["id"] == *id).unwrap();
        contract["name"].as_str().unwrap().to_owned()
    };
    let deployed = contracts.iter().find(|c| c["name"] == "Z").unwrap();
    deployed["linearizedBaseContracts"].as_array().unwrap().iter().map(name).collect()
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn inheritance_matches_solc() {
    let mut random = Rng::seeded(30);
    let cases: Vec<(String, String)> = (0..4000).map(|_| hierarchy(&mut random)).collect();
    let solidity: Vec<String> = cases.iter().map(|(s, _)| s.clone()).collect();
    let theirs = accepted(&solidity);
    let mut deep = 0;
    for (i, (_, barchan)) in cases.iter().enumerate() {
        match checked(barchan) {
            Ok(program) => {
                let tree = theirs.get(&i).unwrap_or_else(|| panic!("only solc refuses\n{barchan}"));
                assert_eq!(program.linearization, linearization(tree), "\n{barchan}");
                deep += usize::from(program.linearization.len() > 3);
            }
            Err(e) => assert!(!theirs.contains_key(&i), "only Barchan refuses: {e}\n{barchan}"),
        }
    }
    let both = theirs.len();
    println!("{} hierarchies, {both} accepted, {deep} of them with more than 3 contracts", cases.len());
    assert!(both > 1000 && deep > 200 && both + 1000 < cases.len(), "{both} accepted, {deep} deep");
}

//! RFC 0030, LANG1: values and arithmetic in Barchan and in Solidity, against exact integer expectations.
//!
//! The fixed examples are `tests/fixtures/lang/values.barchan` and `Values.sol`, with results worked out by hand here.
//! The generated tables cover every width from 8 to 256 bits. Each expectation comes from `lang_values/table.rs`,
//! which computes with unbounded integers. Every call runs on both compilers' builds under both profiles. The tests
//! that need solc and Anvil read them from `BARCHAN_SOLC` and `BARCHAN_ANVIL` and are ignored by default.

mod common;
#[path = "common/lang.rs"]
mod lang_support;
#[path = "lang_values/rules.rs"]
mod rules;
#[path = "lang_values/table.rs"]
mod table;

use std::path::{Path, PathBuf};

use num_bigint::BigInt;

use barchan::codegen::abi::keccak256;
use barchan::lang;
use barchan::tools::anvil::{Node, ReadAnswer, ReadQuery};
use barchan::tools::solc::Profile;

use common::{fixture, tools};
use lang_support::{Expect, Rng, compile_barchan, compile_solidity, parallel, show};
use rules::{Accepts, RULES};
use table::{Table, Ty, convert};

/// How many Anvil nodes the generated tables use.
const NODES: usize = 8;

/// One call and how it must end.
struct Case {
    signature: String,
    args: Vec<[u8; 32]>,
    expect: Expect,
}

impl Case {
    fn data(&self) -> Vec<u8> {
        let mut data = keccak256(self.signature.as_bytes())[..4].to_vec();
        data.extend(self.args.iter().flatten());
        data
    }
}

/// Runs every case on the contract at `address` and lists the ones that end otherwise.
fn check(node: &Node, build: &str, address: &str, cases: &[Case]) -> Vec<String> {
    let data: Vec<Vec<u8>> = cases.iter().map(Case::data).collect();
    let queries: Vec<ReadQuery<'_>> =
        data.iter().map(|data| ReadQuery::Call { to: address, data, value_wei: 0 }).collect();
    let answers = node.read_batch(&queries).unwrap();
    assert_eq!(answers.len(), cases.len());
    cases
        .iter()
        .zip(answers)
        .filter_map(|(case, answer)| {
            let ReadAnswer::Call(got) = answer else { unreachable!("only calls were sent") };
            let want = case.expect.outcome();
            (got != want).then(|| {
                let args: Vec<String> = case.args.iter().map(hex::encode).collect();
                format!("{build}: {}({}) {}, not {}", case.signature, args.join(", "), show(&got), show(&want))
            })
        })
        .collect()
}

fn first(differences: &[String]) -> String {
    differences.iter().take(10).cloned().collect::<Vec<_>>().join("\n")
}

/// An integer argument or result as a word.
fn int(v: i128) -> [u8; 32] {
    Ty::Int(256).word(&BigInt::from(v))
}

/// The word that starts with the given bytes.
fn leading(bytes: &[u8]) -> [u8; 32] {
    let mut word = [0; 32];
    word[..bytes.len()].copy_from_slice(bytes);
    word
}

/// The fixed examples: LANG1-V01 to V09 in `tests/fixtures/lang/README.md`.
fn fixed_cases() -> Vec<Case> {
    use Expect::{Panics, Rejects};
    let returns = |word: [u8; 32]| Expect::Returns(word.to_vec());
    let is = |v: i128| returns(int(v));
    let someone: [u8; 20] = hex::decode("f39fd6e51aad88f6f4ce6ab8827279cfffb92266").unwrap().try_into().unwrap();
    let mut address = [0; 32];
    address[12..].copy_from_slice(&someone);
    let mut int256_min = [0; 32];
    int256_min[0] = 0x80;
    // One bit above an address, and a byte after a `bytes2`: both are malformed arguments.
    let mut wide_address = address;
    wide_address[11] = 1;
    let mut ten_ether = [0; 32];
    ten_ether[16..].copy_from_slice(&10_000_000_000_000_000_000u128.to_be_bytes());

    let table: Vec<(&str, Vec<[u8; 32]>, Expect)> = vec![
        // LANG1-V01: the same input overflows, wraps, or never reaches the addition.
        ("addOne(uint8)", vec![int(254)], is(255)),
        ("addOne(uint8)", vec![int(255)], Panics(0x11)),
        ("addOneWrapping(uint8)", vec![int(255)], is(0)),
        ("addOneGuarded(uint8)", vec![int(254)], is(255)),
        ("addOneGuarded(uint8)", vec![int(255)], Rejects),
        // LANG1-V02: division by zero panics in both modes; only `min / -1` tells them apart.
        ("divideUnsigned(uint8,uint8)", vec![int(7), int(2)], is(3)),
        ("divideUnsigned(uint8,uint8)", vec![int(7), int(0)], Panics(0x12)),
        ("divideUnsignedWrapping(uint8,uint8)", vec![int(7), int(0)], Panics(0x12)),
        ("divide(int8,int8)", vec![int(-7), int(2)], is(-3)),
        ("divide(int8,int8)", vec![int(-7), int(0)], Panics(0x12)),
        ("divide(int8,int8)", vec![int(-128), int(-1)], Panics(0x11)),
        ("divideWrapping(int8,int8)", vec![int(-128), int(-1)], is(-128)),
        ("divideWrapping(int8,int8)", vec![int(-128), int(0)], Panics(0x12)),
        ("remainder(int8,int8)", vec![int(-7), int(2)], is(-1)),
        ("remainder(int8,int8)", vec![int(7), int(-2)], is(1)),
        ("remainder(int8,int8)", vec![int(-128), int(-1)], is(0)),
        ("remainder(int8,int8)", vec![int(7), int(0)], Panics(0x12)),
        ("negate(int8)", vec![int(127)], is(-127)),
        ("negate(int8)", vec![int(-128)], Panics(0x11)),
        ("negateWrapping(int8)", vec![int(-128)], is(-128)),
        // LANG1-V03: −3 shifted right is −2, and halved is −1.
        ("shiftRightOne(int8)", vec![int(-3)], is(-2)),
        ("half(int8)", vec![int(-3)], is(-1)),
        ("shiftRightOne(int8)", vec![int(3)], is(1)),
        ("half(int8)", vec![int(3)], is(1)),
        // LANG1-V04: narrowing 0x1234 keeps 0x34 of the integer and 0x12 of the bytes.
        ("lowByte(uint16)", vec![int(0x1234)], is(0x34)),
        ("firstByte(bytes2)", vec![leading(&[0x12, 0x34])], returns(leading(&[0x12]))),
        ("literalLowByte()", vec![], is(0x34)),
        ("literalFirstByte()", vec![], returns(leading(&[0x12]))),
        // LANG1-V05: widening and reinterpreting.
        ("widen(int8)", vec![int(-3)], is(-3)),
        ("widenBytes(bytes2)", vec![leading(&[0x12, 0x34])], returns(leading(&[0x12, 0x34]))),
        ("addMixed(uint8,uint16)", vec![int(255), int(1)], is(256)),
        ("addMixed(uint8,uint16)", vec![int(1), int(65_535)], Panics(0x11)),
        ("asUnsigned(int8)", vec![int(-3)], is(253)),
        ("asSigned(uint8)", vec![int(253)], is(-3)),
        ("asNumber(bytes4)", vec![leading(&[1, 2, 3, 4])], is(0x0102_0304)),
        ("asBytes(uint32)", vec![int(0x0102_0304)], returns(leading(&[1, 2, 3, 4]))),
        // LANG1-V06: an address keeps all 160 bits.
        ("addressOf(uint160)", vec![address], returns(address)),
        ("numberOf(address)", vec![address], returns(address)),
        ("bytesOf(address)", vec![address], returns(leading(&someone))),
        ("addressOfBytes(bytes20)", vec![leading(&someone)], returns(address)),
        ("below(address,address)", vec![int(1), address], is(1)),
        ("below(address,address)", vec![address, int(1)], is(0)),
        ("someone()", vec![], returns(address)),
        // LANG1-V07: the other panics.
        ("color(uint8)", vec![int(2)], is(2)),
        ("color(uint8)", vec![int(3)], Panics(0x21)),
        ("isGreen(uint8)", vec![int(1)], is(1)),
        ("isGreen(uint8)", vec![int(2)], is(0)),
        ("pick(uint256)", vec![int(3)], is(40)),
        ("pick(uint256)", vec![int(4)], Panics(0x32)),
        ("pick(uint256)", vec![Ty::Uint(256).word(&table::two_to(128))], Panics(0x32)),
        ("check(bool)", vec![int(1)], Expect::Returns(vec![])),
        ("check(bool)", vec![int(0)], Panics(0x01)),
        // LANG1-V08: malformed arguments and calldata are rejected before any code runs.
        ("addOne(uint8)", vec![int(256)], Rejects),
        ("addOneWrapping(uint8)", vec![int(256)], Rejects),
        ("half(int8)", vec![int(128)], Rejects),
        ("half(int8)", vec![int(-129)], Rejects),
        ("firstByte(bytes2)", vec![leading(&[0x12, 0x34, 1])], Rejects),
        ("numberOf(address)", vec![wide_address], Rejects),
        ("isGreen(uint8)", vec![int(3)], Rejects),
        ("check(bool)", vec![int(2)], Rejects),
        ("addMixed(uint8,uint16)", vec![int(1)], Rejects),
        ("pick(uint256)", vec![], Rejects),
        ("nothing()", vec![], Rejects),
        // LANG1-V09: bounds and literals.
        ("bounds()", vec![], Expect::Returns([int(255), int(-128), int(127), int256_min].concat())),
        ("literals()", vec![], Expect::Returns([ten_ether, int(1_000), int(-128)].concat())),
    ];
    table.into_iter().map(|(s, args, expect)| Case { signature: s.to_owned(), args, expect }).collect()
}

fn barchan_text(solc: &Path, text: &str, profile: Profile) -> Result<Vec<u8>, String> {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join(barchan::lang::FILE);
    std::fs::write(&root, text).unwrap();
    compile_barchan(solc, &root, None, profile).map(|c| c.creation)
}

fn solidity_text(solc: &Path, text: &str, name: &str, profile: Profile) -> Result<Vec<u8>, String> {
    let sources = [("Test.sol".to_owned(), text.to_owned())];
    compile_solidity(solc, &sources, &[("Test.sol", name)], profile).map(|mut c| c.remove(0).creation)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Language {
    Barchan,
    Solidity,
}

fn fixed_examples(language: Language) {
    let (solc, anvil) = tools();
    let node = Node::start(&anvil).unwrap();
    for profile in Profile::ALL {
        let creation = match language {
            Language::Barchan => {
                compile_barchan(&solc, &fixture("lang/values.barchan"), None, profile).unwrap().creation
            }
            Language::Solidity => {
                solidity_text(&solc, &std::fs::read_to_string(fixture("lang/Values.sol")).unwrap(), "Values", profile)
                    .unwrap()
            }
        };
        let (address, _) = node.deploy(&creation).unwrap();
        let cases = fixed_cases();
        let found = check(&node, &format!("{language:?} {profile}"), &address, &cases);
        assert!(found.is_empty(), "{} of {} differ:\n{}", found.len(), cases.len(), first(&found));
        println!("{language:?} {profile}: {} fixed cases agree", cases.len());
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn barchan_gives_the_fixed_results() {
    fixed_examples(Language::Barchan);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn solidity_gives_the_fixed_results() {
    fixed_examples(Language::Solidity);
}

/// Every operator and conversion at every width. A width's three tables become three contracts per build.
fn generated(language: Language) {
    let (solc, anvil) = tools();
    let mut rng = Rng::fresh("value tables");
    let tables: Vec<Table> = (1..=32).flat_map(|bytes| table::tables(8 * bytes, &mut rng)).collect();
    let jobs: Vec<(&Table, Profile)> = tables.iter().flat_map(|t| Profile::ALL.map(|p| (t, p))).collect();
    // One node answers a call at a time, so several nodes share the work.
    let shares: Vec<&[(&Table, Profile)]> = jobs.chunks(jobs.len().div_ceil(NODES)).collect();
    let results = parallel(shares.len(), |i| {
        let node = Node::start(&anvil).unwrap();
        let mut calls = 0;
        let mut found = vec![];
        for (table, profile) in shares[i] {
            let creation = match language {
                Language::Barchan => barchan_text(&solc, &table.barchan(), *profile),
                Language::Solidity => solidity_text(&solc, &table.solidity(), &table.name, *profile),
            }
            .unwrap_or_else(|e| panic!("{} {profile}: {e}", table.name));
            let (address, _) = node.deploy(&creation).unwrap_or_else(|e| panic!("{} {profile}: {e:#}", table.name));
            let cases = table_cases(table);
            calls += cases.len();
            found.extend(check(&node, &format!("{language:?} {} {profile}", table.name), &address, &cases));
        }
        (calls, found)
    });
    let calls: usize = results.iter().map(|(calls, _)| calls).sum();
    let found: Vec<String> = results.into_iter().flat_map(|(_, found)| found).collect();
    assert!(found.is_empty(), "{} of {calls} differ:\n{}", found.len(), first(&found));
    println!("{language:?}: {calls} calls to {} contracts agree", jobs.len());
}

fn table_cases(table: &Table) -> Vec<Case> {
    let of = |op: &table::Op| -> Vec<Case> {
        let case = |i: &Vec<BigInt>| Case { signature: op.signature(), args: op.args(i), expect: op.expect(i) };
        op.inputs.iter().map(case).collect()
    };
    table.ops.iter().flat_map(of).collect()
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn barchan_agrees_with_the_tables() {
    generated(Language::Barchan);
}

/// solc shares nothing with this repository's compiler, so this checks the tables themselves.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn solidity_agrees_with_the_tables() {
    generated(Language::Solidity);
}

/// One truncation rule for both casts gives a wrong value for every pair of widths, whichever rule it is.
#[test]
fn the_tables_tell_the_two_truncations_apart() {
    for n in 2..=32u32 {
        for m in 1..n {
            // The bytes 1, 2, … n: no two parts of it are equal.
            let v = BigInt::from_bytes_be(num_bigint::Sign::Plus, &(1..=n as u8).collect::<Vec<u8>>());
            let first = convert(Ty::Bytes(n), Ty::Bytes(m), &v);
            let low = convert(Ty::Uint(8 * n), Ty::Uint(8 * m), &v);
            assert_ne!(first, low, "bytes{n} to bytes{m}");
            assert_eq!(first, BigInt::from_bytes_be(num_bigint::Sign::Plus, &(1..=m as u8).collect::<Vec<u8>>()));
        }
    }
}

/// Mutants that use one truncation rule for both casts, a precondition that panics, and an addition that wraps. Each
/// is written in the source as what the faulty compiler would compute.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_fixed_results_catch_mutants() {
    let (solc, anvil) = tools();
    let node = Node::start(&anvil).unwrap();
    let mutants = [
        ("return bytes1(x);", "return bytes1(uint8(uint16(x)));", "firstByte(bytes2)"),
        (
            "return uint8(x); }\n    fn firstByte",
            "return uint8(bytes1(bytes2(x))); }\n    fn firstByte",
            "lowByte(uint16)",
        ),
        ("require(x < uint8.max);", "", "addOneGuarded(uint8)"),
        ("uint8 { return x + 1; }", "uint8 { return x +% 1; }", "addOne(uint8)"),
        ("return x >> 1;", "return x / 2;", "shiftRightOne(int8)"),
    ];
    for (from, to, caught) in mutants {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("values.barchan");
        let text = std::fs::read_to_string(fixture("lang/values.barchan")).unwrap();
        // `bytes1(x)` also occurs on a literal, so the first occurrence is the one to change.
        std::fs::write(&root, text.replacen(from, to, 1)).unwrap();
        assert!(text.contains(from), "`{from}`");
        let creation = compile_barchan(&solc, &root, None, Profile::Default).unwrap().creation;
        let (address, _) = node.deploy(&creation).unwrap();
        let found = check(&node, "mutant", &address, &fixed_cases());
        assert!(!found.is_empty() && found.iter().all(|d| d.contains(caught)), "`{to}`:\n{}", first(&found));
        println!("`{to}` caught: {}", found[0]);
    }
}

/// The rules that `accepted` decides otherwise than `wanted` says.
fn misjudged(accepted: impl Fn(&str, &str) -> Result<(), String>, wanted: impl Fn(Accepts) -> bool) -> Vec<String> {
    let judge = |(accepts, ty, value): &(Accepts, &str, &str)| match (accepted(ty, value), wanted(*accepts)) {
        (Ok(()), false) => Some(format!("accepted `{value}` as {ty}")),
        (Err(e), true) => Some(format!("refused `{value}` as {ty}: {e}")),
        _ => None,
    };
    RULES.iter().filter_map(judge).collect()
}

#[test]
fn barchan_accepts_only_the_legal_conversions() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join(barchan::lang::FILE);
    let check = |ty: &str, value: &str| {
        std::fs::write(&root, rules::barchan(ty, value)).unwrap();
        let loaded = lang::load::load(&root).map_err(|e| format!("{e:#}"))?;
        lang::check::check(&loaded).map(drop).map_err(|e| e.to_string())
    };
    let found = misjudged(check, |accepts| accepts == Accepts::Both);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn solidity_accepts_only_the_legal_conversions() {
    let solc = PathBuf::from(std::env::var_os("BARCHAN_SOLC").expect("BARCHAN_SOLC"));
    let check =
        |ty: &str, value: &str| solidity_text(&solc, &rules::solidity(ty, value), "Rule", Profile::Default).map(drop);
    let found = misjudged(check, |accepts| accepts != Accepts::Neither);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

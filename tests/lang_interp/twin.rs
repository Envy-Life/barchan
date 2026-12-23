//! RFC 0034: the interpreter against a Solidity twin on Anvil: results, logs and every raw slot that either one wrote.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use barchan::address::Address;
use barchan::lang::interp::{Log, Word};
use barchan::tools::anvil::{self, Node};
use barchan::tools::solc::Profile;

use super::lang_common::{Rng, compile_solidity};
use super::*;

const BAR_TYPES: &str = "enum Mode { Off, On, Auto }
struct Inner { a: uint8, b: uint128, c: uint256, d: bytes3 }
struct Row { id: uint16, n: int24, note: string, xs: [uint24], inner: Inner, trio: [uint8; 3], mode: Mode }
struct Vault { total: uint96, seen: address => bool, row: Row, by: string => Inner }
";
const BAR_WORDS: &str = "
    storage public a: uint128;
    storage public b: int64;
    storage public flag: bool;
    storage public tag: bytes3;
    storage public lone: int16;
    storage public text: string;
    storage public raw: bytes;
    storage public small: [uint24];
    storage public nested: [[uint24]];
    storage public names: [string];
    storage public eleven: [uint24; 11];
    storage public grid: [[int64]; 3];
    storage public last: bytes4;
    storage transient t1: uint64;
    storage transient t2: bytes5;
    event Words(a: uint128 indexed, tag: bytes3 indexed, b: int64, flag: bool);
    event Shapes(xs: [[uint24]] indexed, note: string indexed, names: [string]);
    event Quiet(a: uint8 indexed, xs: [uint24; 11] indexed, names: [string] indexed, raw: bytes indexed) anonymous;
    fn setWords(x: uint128, y: int64, f: bool, t: bytes3, l: int16, z: bytes4) external {
        a = x; b = y; flag = f; tag = t; lone = l; last = z;
        emit Words(x, t, y, f);
    }
    fn addWords(y: int64) external { b += y; lone -= 1; a +%= 1; }
    fn dropWords() external { delete tag; delete b; }
    fn setText(s: string, r: bytes) external { text = s; raw = r; }
    fn dropText() external { delete text; }
    fn setSmall(xs: [uint24]) external { small = xs; }
    fn pushSmall(x: uint24) external { small.push(x); small.push(); }
    fn popSmall() external { small.pop(); }
    fn dropSmall(i: uint256) external { delete small[i]; }
    fn setNested(xs: [[uint24]]) external { nested = xs; }
    fn pushNested(i: uint256, x: uint24) external { nested[i].push(x); nested.push(nested[i]); }
    fn setNames(xs: [string]) external { names = xs; }
    fn pushName(s: string) external { names.push(s); }
    fn popName() external { names.pop(); }
    fn setEleven(xs: [uint24; 11]) external { eleven = xs; }
    fn setGrid(xs: [[int64]; 3]) external { grid = xs; }
    fn dropGrid() external { delete grid[1]; }
    fn shapes() external {
        emit Shapes(nested, text, names);
        emit Quiet(3, eleven, names, raw);
    }
    fn transients(x: uint64) external -> (uint64, bytes5) {
        let old = t1; t1 = x; t2 = 0x0102030405; t1 += 1;
        return (old + t1, t2);
    }
";
const BAR_ROWS: &str = "
    storage public row: Row;
    storage public byName: string => Inner;
    storage public data: uint256 => int8 => Inner;
    storage public rows: [Row];
    event Hashed(row: Row indexed, inner: Inner indexed);
    fn hash() external { emit Hashed(row, row.inner); }
    event Plain(row: Row, xs: [uint24], raw: bytes);
    fn setRow(r: Row) external { row = r; emit Plain(r, r.xs, bytes(r.note)); }
    fn editRow(x: uint24) external { row.xs.push(x); row.trio[1] = 9; row.inner.d = 0xaabbcc; row.id += 1; }
    fn getRow() external view -> Row { return row; }
    fn dropRow() external { delete row; }
    fn setMaps(k: string, i: Inner, u: uint256, v: int8) external { byName[k] = i; data[u][v] = i; data[u][v].b += 1; }
    fn dropMaps(k: string) external { delete byName[k]; }
    fn pushRow(r: Row) external { rows.push(r); }
    fn copyRow(i: uint256) external { rows[i] = row; }
    fn popRow() external { rows.pop(); }
    fn dropRows() external { delete rows; }
";
const BAR_VAULTS: &str = "
    storage public vaults: [Vault];
    fn pushVault(w: address, r: Row, k: string) external {
        vaults.push();
        let i = vaults.length - 1;
        vaults[i].seen[w] = true; vaults[i].row = r; vaults[i].by[k] = r.inner; vaults[i].total = 5;
    }
    fn popVault() external { vaults.pop(); }
    fn seen(i: uint256, w: address, k: string) external view -> (bool, Inner) { return (vaults[i].seen[w], vaults[i].by[k]); }
    fn echo(r: Row, g: [[int64]; 3], ns: [string], m: [[uint24]]) external pure -> (Row, [[int64]; 3], [string], [[uint24]]) {
        return (r, g, ns, m);
    }
    fn packed(xs: [uint24], g: [bytes2; 3], s: string, i: int24, m: Mode) external pure -> bytes {
        return abi.encodePacked(xs, g, s, i, m);
    }
";
const SOL_TYPES: &str = "// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
enum Mode { Off, On, Auto }
struct Inner { uint8 a; uint128 b; uint256 c; bytes3 d; }
struct Row { uint16 id; int24 n; string note; uint24[] xs; Inner inner; uint8[3] trio; Mode mode; }
struct Vault { uint96 total; mapping(address => bool) seen; Row row; mapping(string => Inner) by; }
";
const SOL_WORDS: &str = "
    uint128 public a;
    int64 public b;
    bool public flag;
    bytes3 public tag;
    int16 public lone;
    string public text;
    bytes public raw;
    uint24[] public small;
    uint24[][] public nested;
    string[] public names;
    uint24[11] public eleven;
    int64[][3] public grid;
    bytes4 public last;
    uint64 transient t1;
    bytes5 transient t2;
    event Words(uint128 indexed a, bytes3 indexed tag, int64 b, bool flag);
    event Shapes(uint24[][] indexed xs, string indexed note, string[] names);
    event Quiet(uint8 indexed a, uint24[11] indexed xs, string[] indexed names, bytes indexed raw) anonymous;
    function setWords(uint128 x, int64 y, bool f, bytes3 t, int16 l, bytes4 z) external {
        a = x; b = y; flag = f; tag = t; lone = l; last = z;
        emit Words(x, t, y, f);
    }
    function addWords(int64 y) external { b += y; lone -= 1; unchecked { a += 1; } }
    function dropWords() external { delete tag; delete b; }
    function setText(string memory s, bytes memory r) external { text = s; raw = r; }
    function dropText() external { delete text; }
    function setSmall(uint24[] memory xs) external { small = xs; }
    function pushSmall(uint24 x) external { small.push(x); small.push(); }
    function popSmall() external { small.pop(); }
    function dropSmall(uint256 i) external { delete small[i]; }
    function setNested(uint24[][] memory xs) external { nested = xs; }
    function pushNested(uint256 i, uint24 x) external { nested[i].push(x); uint24[] memory c = nested[i]; nested.push(c); }
    function setNames(string[] memory xs) external { names = xs; }
    function pushName(string memory s) external { names.push(s); }
    function popName() external { names.pop(); }
    function setEleven(uint24[11] memory xs) external { eleven = xs; }
    function setGrid(int64[][3] memory xs) external { grid = xs; }
    function dropGrid() external { delete grid[1]; }
    function shapes() external {
        emit Shapes(nested, text, names);
        emit Quiet(3, eleven, names, raw);
    }
    function transients(uint64 x) external returns (uint64, bytes5) {
        uint64 old = t1; t1 = x; t2 = 0x0102030405; t1 += 1;
        return (old + t1, t2);
    }
";
const SOL_ROWS: &str = "
    Row public row;
    mapping(string => Inner) public byName;
    mapping(uint256 => mapping(int8 => Inner)) public data;
    Row[] public rows;
    event Hashed(Row indexed row, Inner indexed inner);
    function hash() external { emit Hashed(row, row.inner); }
    event Plain(Row row, uint24[] xs, bytes raw);
    function setRow(Row memory r) external { row = r; emit Plain(r, r.xs, bytes(r.note)); }
    function editRow(uint24 x) external { row.xs.push(x); row.trio[1] = 9; row.inner.d = 0xaabbcc; row.id += 1; }
    function getRow() external view returns (Row memory) { return row; }
    function dropRow() external { delete row; }
    function setMaps(string memory k, Inner memory i, uint256 u, int8 v) external { byName[k] = i; data[u][v] = i; data[u][v].b += 1; }
    function dropMaps(string memory k) external { delete byName[k]; }
    function pushRow(Row memory r) external { rows.push(r); }
    function copyRow(uint256 i) external { rows[i] = row; }
    function popRow() external { rows.pop(); }
    function dropRows() external { delete rows; }
";
const SOL_VAULTS: &str = "
    Vault[] public vaults;
    function pushVault(address w, Row memory r, string memory k) external {
        vaults.push();
        Vault storage v = vaults[vaults.length - 1];
        v.seen[w] = true; v.row = r; v.by[k] = r.inner; v.total = 5;
    }
    function popVault() external { vaults.pop(); }
    function seen(uint256 i, address w, string memory k) external view returns (bool, Inner memory) { return (vaults[i].seen[w], vaults[i].by[k]); }
    function echo(Row memory r, int64[][3] memory g, string[] memory ns, uint24[][] memory m) external pure
        returns (Row memory, int64[][3] memory, string[] memory, uint24[][] memory) { return (r, g, ns, m); }
    function packed(uint24[] memory xs, bytes2[3] memory g, string memory s, int24 i, Mode m) external pure returns (bytes memory) {
        return abi.encodePacked(xs, g, s, i, m);
    }
";

/// The same members in both languages. One Solidity contract would be larger than a node accepts.
const TWINS: [(&str, &str); 3] = [(BAR_WORDS, SOL_WORDS), (BAR_ROWS, SOL_ROWS), (BAR_VAULTS, SOL_VAULTS)];

fn twin(i: usize) -> Program {
    program(&format!("{BAR_TYPES}contract Twin layout packed {{{}}}", TWINS[i].0))
}

const INNER: &str = "(uint8,uint128,uint256,bytes3)";
const LONG: &str = "0123456789abcdef0123456789abcdefXY";

/// Calls as `(signature, arguments)`, in order, for whichever twins have the function. `INNER` and `ROW` stand for the two structs. The storage of one call is
/// the start of the next.
fn script() -> Vec<(String, Vec<String>)> {
    let long = LONG.repeat(3);
    let inner = "(1,2,3,0x0a0b0c)";
    let row = |note: &str, xs: &str| format!("(7,-5,\"{note}\",{xs},{inner},[1,2,3],2)");
    let (big, slight) = (row(&long, "[1,2,3,4,5,6,7,8,9,10,11,12]"), row("hi", "[70000]"));
    let calls: Vec<(&str, Vec<&str>)> = vec![
        ("setWords(uint128,int64,bool,bytes3,int16,bytes4)", vec!["5", "-7", "true", "0x112233", "-2", "0xdeadbeef"]),
        ("addWords(int64)", vec!["9"]),
        ("addWords(int64)", vec!["9223372036854775807"]),
        ("a()", vec![]),
        ("b()", vec![]),
        ("tag()", vec![]),
        ("lone()", vec![]),
        ("last()", vec![]),
        ("dropWords()", vec![]),
        ("setText(string,bytes)", vec!["abc", "0x"]),
        ("setText(string,bytes)", vec![&long, "0x00ff00"]),
        ("text()", vec![]),
        ("setText(string,bytes)", vec![&LONG[..31], "0x"]),
        ("setText(string,bytes)", vec![&LONG[..32], "0x0102"]),
        ("dropText()", vec![]),
        ("setText(string,bytes)", vec![LONG, "0x010203"]),
        ("popSmall()", vec![]),
        ("setSmall(uint24[])", vec!["[1,2,3,4,5,6,7,8,9,10,11,12,13]"]),
        ("popSmall()", vec![]),
        ("dropSmall(uint256)", vec!["3"]),
        ("dropSmall(uint256)", vec!["12"]),
        ("setSmall(uint24[])", vec!["[9,8]"]),
        ("pushSmall(uint24)", vec!["16777215"]),
        ("small(uint256)", vec!["2"]),
        ("small(uint256)", vec!["4"]),
        ("setNested(uint24[][])", vec!["[[1,2,3],[],[4,5,6,7,8,9,10,11,12,13,14,15]]"]),
        ("pushNested(uint256,uint24)", vec!["2", "99"]),
        ("nested(uint256,uint256)", vec!["3", "12"]),
        ("nested(uint256,uint256)", vec!["1", "0"]),
        ("setNested(uint24[][])", vec!["[[],[8]]"]),
        ("setNames(string[])", vec!["[\"a\",\"0123456789abcdef0123456789abcdefXY\",\"\"]"]),
        ("pushName(string)", vec![&long]),
        ("names(uint256)", vec!["3"]),
        ("popName()", vec![]),
        ("setNames(string[])", vec!["[\"b\",\"cc\"]"]),
        ("setRow(ROW)", vec![&big]),
        ("row()", vec![]),
        ("getRow()", vec![]),
        ("hash()", vec![]),
        ("editRow(uint24)", vec!["77"]),
        ("hash()", vec![]),
        ("pushRow(ROW)", vec![&big]),
        ("pushRow(ROW)", vec![&slight]),
        ("copyRow(uint256)", vec!["1"]),
        ("rows(uint256)", vec!["1"]),
        ("setRow(ROW)", vec![&slight]),
        ("copyRow(uint256)", vec!["0"]),
        ("copyRow(uint256)", vec!["2"]),
        ("rows(uint256)", vec!["2"]),
        ("popRow()", vec![]),
        ("dropRows()", vec![]),
        ("popRow()", vec![]),
        ("dropRow()", vec![]),
        ("hash()", vec![]),
        ("setMaps(string,INNER,uint256,int8)", vec!["key", inner, "4", "-9"]),
        ("setMaps(string,INNER,uint256,int8)", vec![&long, inner, "0", "9"]),
        ("byName(string)", vec!["key"]),
        ("data(uint256,int8)", vec!["4", "-9"]),
        ("dropMaps(string)", vec!["key"]),
        ("setEleven(uint24[11])", vec!["[1,2,3,4,5,6,7,8,9,10,11]"]),
        ("eleven(uint256)", vec!["10"]),
        ("eleven(uint256)", vec!["11"]),
        ("setGrid(int64[][3])", vec!["[[1,-2,3,-4,5],[6],[]]"]),
        ("grid(uint256,uint256)", vec!["0", "3"]),
        ("setGrid(int64[][3])", vec!["[[-1],[2,3,4,5,6,7,8,9,10],[1]]"]),
        ("dropGrid()", vec![]),
        ("pushVault(address,ROW,string)", vec!["0x00000000000000000000000000000000000000a1", &big, "k"]),
        ("vaults(uint256)", vec!["0"]),
        ("popVault()", vec![]),
        ("pushVault(address,ROW,string)", vec!["0x00000000000000000000000000000000000000a2", &slight, "j"]),
        ("seen(uint256,address,string)", vec!["0", "0x00000000000000000000000000000000000000a1", "k"]),
        ("transients(uint64)", vec!["41"]),
        ("transients(uint64)", vec!["1"]),
        ("shapes()", vec![]),
        ("packed(uint24[],bytes2[3],string,int24,uint8)", vec!["[1,2]", "[0x0102,0x0304,0x0506]", "abc", "-2", "1"]),
    ];
    let mut out: Vec<(String, Vec<String>)> =
        calls.into_iter().map(|(s, args)| (s.to_owned(), args.into_iter().map(str::to_owned).collect())).collect();
    out.push(echo(&big));
    for (signature, _) in &mut out {
        *signature = signature.replace("ROW", &format!("(uint16,int24,string,uint24[],{INNER},uint8[3],uint8)"));
        *signature = signature.replace("INNER", INNER);
    }
    out
}

fn echo(row: &str) -> (String, Vec<String>) {
    let args = [row, "[[1,-2],[],[3]]", "[\"one\",\"two\",\"three\"]", "[[1,2],[3]]"];
    ("echo(ROW,int64[][3],string[],uint24[][])".to_owned(), args.map(str::to_owned).into())
}

/// `cast calldata`, an encoder that is neither ours nor solc's.
fn cast(signature: &str, args: &[String]) -> Vec<u8> {
    let cast = std::env::var("BARCHAN_CAST").expect("BARCHAN_CAST");
    let out = Command::new(cast).args(["calldata", signature, "--"]).args(args).output().unwrap();
    assert!(out.status.success(), "{signature} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    hex::decode(String::from_utf8(out.stdout).unwrap().trim().strip_prefix("0x").unwrap()).unwrap()
}

/// The twin on a node, and the interpreter's contract at the same address.
struct Pair<'p> {
    node: Node,
    at: String,
    machine: Machine<'p>,
    slots: BTreeSet<Word>,
}

impl<'p> Pair<'p> {
    fn new(solc: &Path, anvil: &Path, i: usize, program: &'p Program, profile: Profile) -> Pair<'p> {
        let sources = [("Twin.sol".to_owned(), format!("{SOL_TYPES}contract Twin {{{}}}", TWINS[i].1))];
        let compiled = compile_solidity(solc, &sources, &[("Twin.sol", "Twin")], profile).unwrap();
        let node = Node::start(anvil).unwrap();
        let (at, _) = node.deploy(&compiled[0].creation).unwrap();
        let address = Address(hex::decode(at.strip_prefix("0x").unwrap()).unwrap().try_into().unwrap());
        let machine = Machine::new(program, None, address).unwrap();
        Pair { node, at, machine, slots: BTreeSet::new() }
    }

    /// Puts one word into both.
    fn seed(&mut self, slot: Word, value: Word) {
        self.node.set_storage_word(&self.at, &slot, value).unwrap();
        self.machine.set_storage(slot, value);
        self.slots.insert(slot);
    }

    /// Sends one transaction to both and compares everything that it did.
    fn step(&mut self, data: &[u8], what: &str) {
        let mined = self.node.transact(&self.at, data, 0).unwrap();
        let trace = self.node.trace(&mined.hash).unwrap();
        self.slots.extend(trace.stores.iter().map(|s| s.slot));
        match self.machine.call(self.node.default_sender(), data).unwrap() {
            Outcome::Returned { data, logs, writes } => {
                assert!(mined.success, "{what}: only Solidity reverts, with 0x{}", hex::encode(&trace.output));
                assert_eq!(dump(&data), dump(&trace.output), "{what}");
                let theirs: Vec<Log> = mined.logs.into_iter().map(|l| Log { topics: l.topics, data: l.data }).collect();
                assert_eq!(logs, theirs, "{what}");
                self.slots.extend(writes.iter().map(|(slot, _)| *slot));
            }
            Outcome::Reverted { data } => {
                assert!(!mined.success, "{what}: only the interpreter reverts, with 0x{}", hex::encode(&data));
                assert_eq!(hex::encode(data), hex::encode(&trace.output), "{what}");
            }
        }
        for slot in &self.slots {
            let ours = self.machine.storage().get(slot).copied().unwrap_or_default();
            let theirs = self.node.storage_word(&self.at, slot).unwrap();
            assert_eq!(hex::encode(ours), hex::encode(theirs), "{what}: slot {}", hex::encode(slot));
        }
    }
}

#[test]
#[ignore = "needs the pinned solc, Anvil and cast"]
fn storage_logs_and_results_agree_with_a_solidity_twin() {
    let (solc, anvil) = common::tools();
    let programs: Vec<Program> = (0..TWINS.len()).map(twin).collect();
    let script: Vec<(String, String, Vec<u8>)> = script()
        .into_iter()
        .map(|(s, args)| (s.split('(').next().unwrap().to_owned(), format!("{s} {args:?}"), cast(&s, &args)))
        .collect();
    let has = |i: usize, name: &str| programs[i].entries.iter().any(|e| e.name == name);
    for (name, what, _) in &script {
        assert_eq!((0..TWINS.len()).filter(|i| has(*i, name)).count(), 1, "{what}");
    }
    let done = parallel(TWINS.len() * Profile::ALL.len(), |job| {
        let (i, profile) = (job % TWINS.len(), Profile::ALL[job / TWINS.len()]);
        let mut pair = Pair::new(&solc, &anvil, i, &programs[i], profile);
        let mut steps = 0;
        for (_, what, data) in script.iter().filter(|(name, ..)| has(i, name)) {
            pair.step(data, what);
            steps += 1;
        }
        if i == 0 {
            corrupt_words(&mut pair);
        }
        (steps, pair.slots.len())
    });
    println!("(scripted transactions, slots) that agree, for each twin and profile: {done:?}");
}

/// Words that no program stores.
fn corrupt_words(pair: &mut Pair) {
    // `text` is in slot 2: a long form that is too short, and the reverse.
    let set = cast("setText(string,bytes)", &["abc".to_owned(), "0x".to_owned()]);
    for corrupt in [1u128, 63, 64, 254] {
        pair.seed(word(&n(2)), word(&n(corrupt)));
        for call in ["text()", "dropText()", "shapes()"] {
            pair.step(&encoded_call(call, &[]), &format!("{call} of {corrupt}"));
        }
        pair.step(&set, &format!("setText over {corrupt}"));
    }
    pair.seed(word(&n(2)), [0; 32]);
    // Slot 1 holds `lone` alone, and every other byte is dirty.
    pair.seed(word(&n(1)), [0xff; 32]);
    for (call, args) in [("lone()", vec![]), ("addWords(int64)", vec![n(0)]), ("lone()", vec![])] {
        pair.step(&encoded_call(call, &args), &format!("{call} with dirty neighbours"));
    }
}

/// Changes one word or the length of valid calldata, and compares what the two decoders make of it.
#[test]
#[ignore = "needs the pinned solc, Anvil and cast"]
fn damaged_calldata_decodes_as_in_solidity() {
    let (solc, anvil) = common::tools();
    let program = twin(2);
    let inner = "(1,2,3,0x0a0b0c)";
    let script = script();
    let (signature, _) = script.last().unwrap();
    let (_, args) = echo(&format!("(7,-5,\"{LONG}\",[1,2],{inner},[1,2,3],2)"));
    let valid = cast(signature, &args);
    let mut rng = Rng::seeded(34);
    let size = (valid.len() - 4) as u64;
    let damaged: Vec<Vec<u8>> = (0..3000)
        .map(|_| {
            let mut data = valid.clone();
            for _ in 0..=rng.below(2) {
                let at = 4 + 32 * rng.below(data.len() / 32);
                let value = match rng.below(8) {
                    0 => pow2(256) - n(1 + rng.below(64) as u128),
                    1 => pow2(8 * (1 + rng.below(31)) as u32),
                    2 => n(rng.below(5) as u128),
                    _ => n(u128::from(32 * (rng.next() % (size / 32 + 1)))),
                };
                data[at..at + 32].copy_from_slice(&word(&value));
            }
            if rng.below(4) == 0 {
                data.truncate(4 + rng.below(data.len() - 4));
            }
            data
        })
        .collect();
    let mut pair = Pair::new(&solc, &anvil, 2, &program, Profile::ALL[0]);
    let calls: Vec<(&[u8], u64)> = damaged.iter().map(|d| (d.as_slice(), 0)).collect();
    let theirs: Vec<anvil::Outcome> =
        calls.chunks(100).flat_map(|calls| pair.node.call_batch(&pair.at, calls).unwrap()).collect();
    let (mut returned, mut rejected, mut allocations) = (0, 0, 0);
    for (data, theirs) in damaged.iter().zip(theirs) {
        match (pair.machine.call(ALICE, data).unwrap(), theirs) {
            (Outcome::Returned { data: ours, .. }, anvil::Outcome::Returned(theirs)) => {
                assert_eq!(dump(&ours), dump(&theirs), "0x{}", hex::encode(data));
                returned += 1;
            }
            (Outcome::Reverted { data: ours }, anvil::Outcome::Reverted(theirs)) => {
                assert!(ours.is_empty(), "0x{}", hex::encode(data));
                // The one intended difference: Solidity allocates a huge length before it looks for the data.
                if theirs == panics(0x41) {
                    allocations += 1;
                } else {
                    assert!(theirs.is_empty(), "0x{} for 0x{}", hex::encode(theirs), hex::encode(data));
                    rejected += 1;
                }
            }
            (ours, theirs) => panic!("{ours:?}\n{theirs:?}\n0x{}", hex::encode(data)),
        }
    }
    println!("{returned} returned, {rejected} rejected, {allocations} where Solidity panics with 0x41");
    assert!(returned > 300 && rejected > 300, "{returned} {rejected}");
}

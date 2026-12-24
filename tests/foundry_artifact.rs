//! RFC 0029: the Foundry-shaped artifact of real exports, compared with solc's own output for the hand-written
//! references, followed on a mined revert, and read by Forge and Cast without edits.

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};
use tempfile::TempDir;

use barchan::address::Address;
use barchan::artifacts;
use barchan::codegen::abi::keccak256;
use barchan::foundry;
use barchan::inputs;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::bazel;
use barchan::tools::solc::Profile;
use barchan::wrapper::WrapperFile;

mod common;
use common::{
    declared, example, example_dir, fake_solc, fixture, manifest, publish, publish_with, tools, write_manifest,
};

/// Publishes the example `name` from its real export and returns its directory.
fn published(tmp: &Path, solc: &Path, name: &str, profile: Profile) -> PathBuf {
    let export = format!("{name}/real-{name}");
    publish_with(&tmp.join(profile.name()), solc, &export, Some(&declared(name)), profile)
}

fn artifact(dir: &Path, name: &str, solc: &Path) -> Value {
    let p = artifacts::published(dir).unwrap();
    foundry::artifact(&p, Some(("CONTRACT", &example(name, "CONTRACT"))), solc).unwrap()
}

#[test]
fn a_source_must_declare_the_published_contract() {
    let tmp = TempDir::new().unwrap();
    let solc = fake_solc(tmp.path());
    let dir = publish(tmp.path(), &solc, "real-counter", None);
    let p = artifacts::published(&dir).unwrap();
    let err = foundry::artifact(&p, Some(("CONTRACT", &example("token", "CONTRACT"))), &solc).unwrap_err();
    assert!(err.to_string().contains("not built from a contract plan"), "{err}");
    // solc's `@use-src` takes printable ASCII only, and the name is inside quotes.
    for name in ["", "a\"b", "a\\b", "a\nb", "a\u{2028}b", "⌊a⌋"] {
        let err = foundry::artifact(&p, Some((name, "")), &solc).unwrap_err();
        assert!(err.to_string().contains("cannot name a source"), "{name:?}: {err}");
    }
}

/// One decoded source-map entry: start, length, file and jump.
type Entry = (i64, i64, i64, String);

/// Decodes solc's compressed source map: an empty or absent field repeats the previous entry's. An instruction has no
/// file until an entry names one, so the file starts at -1, as solc's own compression assumes.
fn decode(map: &str) -> Vec<Entry> {
    let mut last = ["0".to_owned(), "0".to_owned(), "-1".to_owned(), "-".to_owned()];
    map.split(';')
        .map(|entry| {
            for (field, new) in last.iter_mut().zip(entry.split(':')).filter(|(_, new)| !new.is_empty()) {
                *field = new.to_owned();
            }
            let n = |i: usize| last[i].parse().unwrap();
            (n(0), n(1), n(2), last[3].clone())
        })
        .collect()
}

/// The program counter of each instruction, reading any data after the code as instructions too.
fn instructions(code: &[u8]) -> Vec<usize> {
    let mut out = vec![];
    let mut pc = 0;
    while pc < code.len() {
        out.push(pc);
        pc += 1 + if (0x60..=0x7f).contains(&code[pc]) { usize::from(code[pc]) - 0x5f } else { 0 };
    }
    out
}

/// Whether `map` has one entry for each instruction of the runtime `code`. The optimizer may keep constants after the
/// code, as an INVALID and then whole words, which solc does not map.
fn fits(map: &[Entry], code: &[u8]) -> bool {
    let pcs = instructions(code);
    match pcs.get(map.len()) {
        None => pcs.len() == map.len(),
        Some(&end) => code[end] == 0xfe && (code.len() - end - 1).is_multiple_of(32),
    }
}

/// The text of `content` that the source-map entry `e` covers.
fn covered<'a>(content: &'a str, e: &Entry) -> &'a str {
    &content[e.0 as usize..(e.0 + e.1) as usize]
}

fn hex_field(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap().strip_prefix("0x").unwrap()).unwrap()
}

/// solc's own `storageLayout` for a hand-written reference.
fn solc_layout(solc: &Path, source: &Path) -> Value {
    let dir = TempDir::new().unwrap();
    let out =
        Command::new(solc).args(["--storage-layout", "--output-dir"]).arg(dir.path()).arg(source).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let [file] =
        std::fs::read_dir(dir.path()).unwrap().map(|e| e.unwrap().path()).collect::<Vec<_>>().try_into().unwrap();
    serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap()
}

/// A layout without what names it: the AST identifiers, the contract and the fields' labels.
fn shape(layout: &Value) -> Value {
    let mut layout = layout.clone();
    for entry in layout["storage"].as_array_mut().unwrap() {
        let entry = entry.as_object_mut().unwrap();
        assert!(entry["astId"].is_u64() && entry["contract"].is_string() && entry["label"].is_string());
        entry.retain(|k, _| !matches!(k.as_str(), "astId" | "contract" | "label"));
    }
    layout.as_object_mut().unwrap().remove("layoutRule");
    layout
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn layouts_equal_solcs_and_maps_cover_the_published_code() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    for (name, reference) in [("token", "token/ReferenceToken.sol"), ("pool", "pool/ReferencePool.sol")] {
        let mut built = vec![];
        for profile in Profile::ALL {
            let dir = published(tmp.path(), &solc, name, profile);
            let a = artifact(&dir, name, &solc);
            assert_eq!(
                (&a["schema"], &a["storageLayout"]["layoutRule"]),
                (&json!("barchan.foundry-artifact/2"), &json!("whole"))
            );
            assert_eq!(shape(&a["storageLayout"]), shape(&solc_layout(&solc, &fixture(reference))), "{name}");
            assert_eq!(a["settings"]["profile"], profile.name());
            let content = a["sources"]["CONTRACT"]["content"].as_str().unwrap();
            for (key, file) in [("bytecode", "creation.hex"), ("deployedBytecode", "runtime.hex")] {
                let published = std::fs::read_to_string(dir.join(file)).unwrap();
                assert_eq!(a[key]["object"], published.trim(), "{name}: {file}");
                let map = decode(a[key]["sourceMap"].as_str().unwrap());
                for (start, len, source, _) in &map {
                    // solc leaves an instruction of its own, such as INVALID, unmapped with file -1.
                    let mapped = *source == 0 && start + len <= content.len() as i64;
                    assert!(mapped || (*source, *start) == (-1, -1), "{name}: {key}: {start}:{len}:{source}");
                }
                if key == "deployedBytecode" {
                    assert!(fits(&map, &hex_field(&a[key]["object"])), "{name}: {profile}");
                    built.push((map, hex_field(&a[key]["object"])));
                }
            }
        }
        let [(default_map, default_code), (optimized_map, optimized_code)] = built.as_slice() else { unreachable!() };
        assert!(!fits(default_map, optimized_code), "{name}: the default build's map on optimized code");
        assert!(!fits(optimized_map, default_code), "{name}: the optimized build's map on default code");
    }
}

/// The optimizer keeps the repeated topic of this constructor as data after the runtime. The creation map must end
/// where the creation code does, and each event's instructions must still map to its own statement.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_constructor_that_repeats_an_event_maps_to_both_statements() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    let path = common::repo("compat/cases/contracts/constructor-repeats-event.CONTRACT");
    let text = std::fs::read_to_string(&path).unwrap();
    let plan = WrapperFile::from_declared(text.clone().into_bytes(), &path).unwrap();
    let config = String::from_utf8(plan.bytes).unwrap();
    for profile in Profile::ALL {
        let out = tmp.path().join(profile.name());
        let dir = publish_with(&out, &solc, "contract/real-balance_math", Some(&config), profile);
        let a = foundry::artifact(&artifacts::published(&dir).unwrap(), Some(("CONTRACT", &text)), &solc).unwrap();
        let (creation, runtime) = (hex_field(&a["bytecode"]["object"]), hex_field(&a["deployedBytecode"]["object"]));
        let start = creation.windows(runtime.len()).position(|w| w == runtime).expect("the object holds its runtime");
        let after = creation.len() - start - runtime.len();
        assert_eq!(after, if profile == Profile::Optimized { 32 } else { 0 }, "{profile}: data after the runtime");
        let map = decode(a["bytecode"]["sourceMap"].as_str().unwrap());
        // solc separates the runtime with an INVALID that it does not map.
        assert_eq!(creation[start - 1], 0xfe, "{profile}");
        let pcs = instructions(&creation[..start - 1]);
        assert_eq!(map.len(), pcs.len(), "{profile}: one entry for each creation instruction");
        let logs = pcs.iter().zip(&map).filter(|(pc, _)| (0xa0..=0xa4).contains(&creation[**pc]));
        let logs: Vec<&str> = logs.map(|(_, e)| covered(&text, e)).collect();
        assert_eq!(logs, ["emit Minted(holder, amount)", "emit Minted(0, 7)"], "{profile}");
    }
}

/// The texts that `map` gives the instructions of `code` with opcode `op`.
fn mapped<'a>(content: &'a str, code: &[u8], map: &[Entry], op: u8) -> Vec<&'a str> {
    let found = instructions(code).into_iter().zip(map).filter(|(pc, _)| code[*pc] == op);
    found.map(|(_, e)| covered(content, e)).collect()
}

/// Without a `CONTRACT`, the maps point into the published Yul, at the very line whose code each instruction is.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn without_a_source_maps_lead_to_lines_of_the_published_yul() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    for name in ["token", "pool"] {
        for profile in Profile::ALL {
            let dir = published(tmp.path(), &solc, name, profile);
            let a = foundry::artifact(&artifacts::published(&dir).unwrap(), None, &solc).unwrap();
            let file = format!("{name}.yul");
            let yul = std::fs::read_to_string(dir.join(&file)).unwrap();
            assert_eq!(a["sources"].as_object().unwrap().keys().collect::<Vec<_>>(), [&file]);
            assert_eq!(a["sources"][&file]["content"], yul.as_str());
            let code = hex_field(&a["deployedBytecode"]["object"]);
            let map = decode(a["deployedBytecode"]["sourceMap"].as_str().unwrap());
            assert!(fits(&map, &code), "{name}: {profile}");
            // SLOAD, SSTORE, LOG3, CALL and KECCAK256 each come from a line that names them.
            for (op, builtin) in
                [(0x54, "sload("), (0x55, "sstore("), (0xa3, "log3("), (0xf1, "call("), (0x20, "keccak256(")]
            {
                let lines = mapped(&yul, &code, &map, op);
                assert!(!lines.is_empty() || (name == "token") == (op == 0xf1), "{name}: {profile}: no {builtin}");
                assert!(lines.iter().all(|l| l.contains(builtin)), "{name}: {profile}: {builtin} {lines:?}");
            }
            // The first jump tests the value, and one for each endpoint then tests the selector.
            let endpoints = a["methodIdentifiers"].as_object().unwrap().len();
            let jumps = &mapped(&yul, &code, &map, 0x57)[1..=endpoints];
            assert!(jumps.iter().all(|l| *l == "switch shr(224, calldataload(0))"), "{name}: {profile}: {jumps:?}");
        }
    }
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_wrong_source_or_profile_is_refused() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    let dir = published(tmp.path(), &solc, "token", Profile::Default);
    let p = artifacts::published(&dir).unwrap();
    let err = foundry::artifact(&p, Some(("CONTRACT", &example("token_alt", "CONTRACT"))), &solc).unwrap_err();
    assert!(err.to_string().contains("declares a different contract"), "{err}");
    // A comment changes offsets but not the plan, so the map follows it.
    let shifted = format!("# moved\n{}", example("token", "CONTRACT"));
    let moved = foundry::artifact(&p, Some(("CONTRACT", &shifted)), &solc).unwrap();
    assert_ne!(moved["bytecode"]["sourceMap"], artifact(&dir, "token", &solc)["bytecode"]["sourceMap"]);

    // Relabel the default build as optimized: solc's mapped code is then another runtime.
    common::relabel(&dir, Profile::Optimized);
    let p = artifacts::published(&dir).unwrap();
    let err = foundry::artifact(&p, Some(("CONTRACT", &example("token", "CONTRACT"))), &solc).unwrap_err();
    assert!(err.to_string().contains("differs from the published bytes under the optimized profile"), "{err}");
}

/// The plan holds no parameter names, so only the recorded digest tells a `CONTRACT` that swaps two of them.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_recorded_source_must_be_the_exact_file() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    let dir = published(tmp.path(), &solc, "token", Profile::Default);
    let original = example_dir("token").join("CONTRACT");
    let swapped = tmp.path().join("CONTRACT");
    let text = example("token", "CONTRACT");
    let words = text.split_inclusive(|c: char| !c.is_alphanumeric()).map(|w| match w.strip_prefix("from") {
        Some(end) if end.len() == 1 => format!("to{end}"),
        _ => w.strip_prefix("to").filter(|end| end.len() == 1).map_or(w.to_owned(), |end| format!("from{end}")),
    });
    std::fs::write(&swapped, words.collect::<String>()).unwrap();
    let out = tmp.path().join("token.json");
    let export = |source: &Path| foundry_artifact(&dir, &out, &solc, &["--source", source.to_str().unwrap()]);
    let names = |a: &Value| -> Vec<String> {
        let abi = a["abi"].as_array().unwrap();
        let f = abi.iter().find(|e| e["name"] == "transferFrom").unwrap();
        f["inputs"].as_array().unwrap().iter().map(|i| i["name"].as_str().unwrap().to_owned()).collect()
    };

    // Without a recorded digest, as after a build from `EVM.json`, the swapped names pass, and the command says so.
    assert_eq!(names(&export(&swapped).unwrap().0), ["to", "from", "value"]);
    assert!(export(&swapped).unwrap().1.contains("names:        UNCHECKED"));

    // Record the inputs as `build` does.
    let mut m = manifest(&dir);
    for (name, sha256) in inputs::snapshot(&bazel::locate(&example_dir("token")).unwrap()).unwrap() {
        m["inputs"][name] = json!({ "sha256": sha256 });
    }
    write_manifest(&dir, &m);
    let (a, printed) = export(&original).unwrap();
    assert_eq!(names(&a), ["from", "to", "value"]);
    assert!(!printed.contains("UNCHECKED"), "{printed}");
    let err = export(&swapped).unwrap_err();
    let sha = |path: &Path| inputs::digest(path).unwrap();
    for part in [
        "CONTRACT is not the file that token was built from".to_owned(),
        format!("build.json records SHA-256 {} for the CONTRACT it was built from", sha(&original)),
        format!("the given file has {}", sha(&swapped)),
    ] {
        assert!(err.contains(&part), "{err}\n  expected: {part}");
    }
}

#[test]
fn the_artifact_never_overwrites_its_source() {
    let tmp = TempDir::new().unwrap();
    let solc = fake_solc(tmp.path());
    let dir = publish(tmp.path(), &solc, "real-counter", None);
    let source = tmp.path().join("CONTRACT");
    let text = example("token", "CONTRACT");
    std::fs::write(&source, &text).unwrap();
    let link = tmp.path().join("link");
    std::os::unix::fs::symlink(&source, &link).unwrap();
    let dotted = tmp.path().join("./counter/../CONTRACT");
    for (source, out) in [(&source, &source), (&source, &link), (&link, &source), (&source, &dotted)] {
        let err = foundry_artifact(&dir, out, &solc, &["--source", source.to_str().unwrap()]).unwrap_err();
        assert!(err.contains("is the --source file, which it would overwrite"), "{}: {err}", out.display());
        assert_eq!(std::fs::read_to_string(source).unwrap(), text);
    }
}

/// The statement that a failed transaction's revert came from, as the module documentation of `foundry` says to find
/// it: the last conditional jump of the reverting frame, or, where that maps to an `item` or `extern` declaration, the
/// innermost jump into a function that maps to anything else. Without one, no statement ran.
fn failing_statement<'a>(artifact: &'a Value, steps: &[Value]) -> &'a str {
    let map = decode(artifact["deployedBytecode"]["sourceMap"].as_str().unwrap());
    let pcs = instructions(&hex_field(&artifact["deployedBytecode"]["object"]));
    let content = artifact["sources"]["CONTRACT"]["content"].as_str().unwrap();
    let (mut frames, mut last) = (vec![], None);
    for step in steps {
        let entry = &map[pcs.binary_search(&(step["pc"].as_u64().unwrap() as usize)).unwrap()];
        match (step["op"].as_str().unwrap(), entry.3.as_str()) {
            ("JUMP", "i") => frames.push(entry),
            ("JUMP", "o") => drop(frames.pop()),
            ("JUMPI", _) => last = Some(entry),
            _ => {}
        }
    }
    let last = covered(content, last.expect("a check reached the revert"));
    let shared = |s: &str| s.starts_with("item ") || s.starts_with("extern ") || s.len() == content.len();
    let mut candidates = [last].into_iter().chain(frames.into_iter().rev().map(|e| covered(content, e)));
    candidates.find(|s| !shared(s)).unwrap_or(last)
}

/// The opcode steps of a failed transaction of one call frame.
fn steps(node: &Node, hash: &str) -> Vec<Value> {
    let request = json!({ "jsonrpc": "2.0", "id": 1, "method": "debug_traceTransaction",
        "params": [hash, { "disableMemory": true, "disableStorage": true, "disableStack": true }] });
    let reply: Value = ureq::post(node.url()).send_json(request).unwrap().into_json().unwrap();
    assert_eq!(reply["result"]["failed"], true, "{reply}");
    let steps = reply["result"]["structLogs"].as_array().unwrap().clone();
    assert!(steps.iter().all(|s| s["depth"] == 1), "the failure is in the pool itself");
    steps
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_revert_maps_to_the_statement_that_failed() {
    let (solc, anvil) = tools();
    let tmp = TempDir::new().unwrap();
    let word = |v: u128| [vec![0; 16], v.to_be_bytes().to_vec()].concat();
    let trader = Address([0x11; 20]);
    for profile in Profile::ALL {
        let a = artifact(&published(tmp.path(), &solc, "pool", profile), "pool", &solc);
        let node = Node::start(&anvil).unwrap();
        // The tokens are never reached: each failing check comes before the first external call.
        let tokens = [Address([0xa1; 20]).word(), Address([0xb2; 20]).word()].concat();
        let (pool, _) = node.deploy(&[hex_field(&a["bytecode"]["object"]), tokens].concat()).unwrap();
        node.set_storage_at(&pool, 2, word(1_000).try_into().unwrap()).unwrap();
        node.set_storage_at(&pool, 3, word(10_000).try_into().unwrap()).unwrap();
        let fail = |signature: &str, args: &[Vec<u8>]| -> String {
            let data = [barchan::oracle::selector(signature), args.concat()].concat();
            let mined = node.transact_from(&trader, &pool, &data, 0).unwrap();
            assert!(!mined.success, "{signature}");
            failing_statement(&a, &steps(&node, &mined.hash)).to_owned()
        };
        let swap = "swapXForY(uint256,uint256)";
        assert_eq!(
            fail(swap, &[word(100), word(907)]),
            "let (out, x_after, y_after) = swap_settle(x, y, amountIn, minOut, q, r)",
            "{profile}: 906 Y is below the minimum"
        );
        assert_eq!(
            fail(swap, &[word(0), word(0)]),
            "let (num, den) = swap_quote(x, y, amountIn)",
            "{profile}: a swap of nothing"
        );
        assert_eq!(fail(swap, &[word(100)]), "nonpayable swapXForY(amountIn: uint256, minOut: uint256) -> (uint256)");
        assert_eq!(fail("sharesOf(address)", &[vec![0xff; 32]]), "account: address", "{profile}: a dirty address");
        assert_eq!(fail("unknown()", &[]), example("pool", "CONTRACT"), "{profile}: an unknown selector");
    }
}

/// Runs `program` in `dir` and returns its standard output.
fn run(program: &Path, dir: &Path, args: &[&str]) -> String {
    let out = Command::new(program).current_dir(dir).args(args).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{args:?}: {text}{}", String::from_utf8_lossy(&out.stderr));
    text
}

const DEPLOY_TEST: &str = r#"// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface Vm {
    function getCode(string calldata path) external view returns (bytes memory);
    function getDeployedCode(string calldata path) external view returns (bytes memory);
    function deployCode(string calldata path, bytes calldata args) external returns (address);
    function assertEq(uint256 a, uint256 b) external pure;
    function assertEq(bytes calldata a, bytes calldata b) external pure;
}

contract ArtifactTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function test_the_artifact_deploys_as_published() public {
        address token = vm.deployCode("token.json", abi.encode(address(this), uint256(1000)));
        vm.assertEq(token.code, vm.getDeployedCode("token.json"));
        (bool ok, bytes memory ret) = token.call(abi.encodeWithSignature("transfer(address,uint256)", address(1), 7));
        require(ok && abi.decode(ret, (bool)));
        (, ret) = token.staticcall(abi.encodeWithSignature("balanceOf(address)", address(1)));
        vm.assertEq(abi.decode(ret, (uint256)), 7);
        bytes memory code = bytes.concat(vm.getCode("token.json"), abi.encode(address(this), uint256(1000)));
        address again;
        assembly { again := create(0, add(code, 32), mload(code)) }
        vm.assertEq(again.code, token.code);
    }
}
"#;

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC, and Forge and Cast in BARCHAN_FORGE's directory"]
fn forge_and_cast_read_the_artifact_unedited() {
    let (solc, _) = tools();
    let forge = PathBuf::from(std::env::var("BARCHAN_FORGE").expect("BARCHAN_FORGE"));
    let cast = forge.with_file_name("cast");
    let tmp = TempDir::new().unwrap();
    for profile in Profile::ALL {
        let dir = published(tmp.path(), &solc, "token", profile);
        let project = tmp.path().join(format!("forge-{profile}"));
        std::fs::create_dir_all(project.join("test")).unwrap();
        // The command writes what the test then hands to Forge.
        let source = example_dir("token").join("CONTRACT");
        foundry_artifact(&dir, &project.join("token.json"), &solc, &["--source", source.to_str().unwrap()]).unwrap();
        let config = format!(
            "[profile.default]\nsolc = \"{}\"\nevm_version = \"cancun\"\nfs_permissions = [{{ access = \"read\", path = \"./\" }}]\n",
            solc.display()
        );
        std::fs::write(project.join("foundry.toml"), config).unwrap();
        std::fs::write(project.join("test/Artifact.t.sol"), DEPLOY_TEST).unwrap();
        let text = run(&forge, &project, &["test", "--offline"]);
        assert!(text.contains("1 passed; 0 failed"), "{text}");

        let interface = run(&cast, &project, &["interface", "token.json"]);
        for line in [
            "event Transfer(address indexed from, address indexed to, uint256 value);",
            "function transferFrom(address from, address to, uint256 value) external returns (bool);",
        ] {
            assert!(interface.contains(line), "{interface}");
        }
    }
}

/// Every kind of word type a program stores, each with a value that a wrong offset or width would misread.
const WORDS: &str = "enum Mode { Off, On, Max }
contract Words layout whole {
    storage flag: bool;
    storage small: uint64;
    storage signed: int16;
    storage tag: bytes4;
    storage owner: address;
    storage mode: Mode;
    storage byTag: bytes4 => uint8;
    storage tags: address => bytes4;
    event Tagged(who: address indexed, tag: bytes4);
    constructor(first: address) {
        flag = true; small = 77; signed = -2; tag = 0x11223344; owner = first; mode = Mode.Max;
        byTag[0x11223344] = 9; tags[first] = 0x55667788;
        emit Tagged(first, 0x55667788); emit Tagged(first, 0x11223344);
    }
    fn tagOf(who: address) external view -> bytes4 { return tags[who]; }
    // The optimizer drops this one's comparison, because an unknown selector reverts too.
    fn never() external pure { require(false); }
}
";
/// The same elementary types and mappings in Solidity, for solc's own description of them.
const SOLIDITY_WORDS: &str = "// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
contract Words {
    bool flag; uint64 small; int16 signed; bytes4 tag; address owner;
    mapping(bytes4 => uint8) byTag; mapping(address => bytes32) tags;
}
";

/// Builds the program `text` as the project `name` with the CLI and returns the directory it published.
fn built_program(tmp: &Path, solc: &Path, profile: Profile, name: &str, text: &str) -> PathBuf {
    let (project, out) = (tmp.join(name), tmp.join(format!("out-{profile}")));
    std::fs::create_dir_all(&project).unwrap();
    std::fs::write(project.join("contract.barchan"), text).unwrap();
    let args = ["build".as_ref(), project.as_os_str(), "--out".as_ref(), out.as_os_str()];
    let run = Command::new(env!("CARGO_BIN_EXE_barchan"))
        .args(args)
        .args(["--profile", profile.name()])
        .env("BARCHAN_SOLC", solc)
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    out.join(name)
}

/// The `foundry-artifact` command on `dir`: the artifact it writes and what it prints, or its error text.
fn foundry_artifact(dir: &Path, out: &Path, solc: &Path, more: &[&str]) -> Result<(Value, String), String> {
    let run = Command::new(env!("CARGO_BIN_EXE_barchan"))
        .args(["foundry-artifact".as_ref(), dir.as_os_str(), "--out".as_ref(), out.as_os_str()])
        .args(more)
        .env("BARCHAN_SOLC", solc)
        .output()
        .unwrap();
    if !run.status.success() {
        return Err(String::from_utf8_lossy(&run.stderr).into_owned());
    }
    let artifact = serde_json::from_slice(&std::fs::read(out).unwrap()).unwrap();
    Ok((artifact, String::from_utf8(run.stdout).unwrap()))
}

/// A program's artifact: its bytes, names and layout describe the deployed contract, and its maps lead into the
/// published Yul, the only source it lists. The slots are read back through the layout alone.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL, and Cast beside Anvil"]
fn a_program_exports_a_layout_that_reads_its_storage() {
    let (solc, anvil) = tools();
    let tmp = TempDir::new().unwrap();
    let node = Node::start(&anvil).unwrap();
    let reference = tmp.path().join("Words.sol");
    std::fs::write(&reference, SOLIDITY_WORDS).unwrap();
    let solidity = solc_layout(&solc, &reference);
    for profile in Profile::ALL {
        let dir = built_program(tmp.path(), &solc, profile, "words", WORDS);
        let file = tmp.path().join(format!("words-{profile}.json"));
        let (a, _) = foundry_artifact(&dir, &file, &solc, &[]).unwrap();
        let read = |name: &str| std::fs::read_to_string(dir.join(name)).unwrap();
        assert_eq!(a["bytecode"]["object"], read("creation.hex").trim());
        assert_eq!(a["deployedBytecode"]["object"], read("runtime.hex").trim());
        assert_eq!(a["abi"], serde_json::from_str::<Value>(&read("abi.json")).unwrap());
        assert_eq!(a["contractName"], "Words");
        assert_eq!(a["settings"]["profile"], profile.name());
        let id = |signature| hex::encode(barchan::oracle::selector(signature));
        let ids = json!({ "tagOf(address)": id("tagOf(address)"), "never()": id("never()") });
        assert_eq!(a["methodIdentifiers"], ids);

        // The maps lead to real Yul: the code of every log is an emit's.
        let sources = a["sources"].as_object().unwrap();
        assert_eq!(sources.keys().collect::<Vec<_>>(), ["words.yul"]);
        let yul = read("words.yul");
        assert_eq!(sources["words.yul"]["content"], yul.as_str());
        let runtime = hex_field(&a["deployedBytecode"]["object"]);
        assert!(fits(&decode(a["deployedBytecode"]["sourceMap"].as_str().unwrap()), &runtime), "{profile}");
        let creation = hex_field(&a["bytecode"]["object"]);
        let map = decode(a["bytecode"]["sourceMap"].as_str().unwrap());
        let logs = mapped(&yul, &creation, &map, 0xa2);
        assert!(logs.len() == 2 && logs.iter().all(|l| l.starts_with("log2(")), "{profile}: {logs:?}");

        let holder = Address([0xa1; 20]);
        let (at, code) = node.deploy(&[creation, holder.word().to_vec()].concat()).unwrap();
        assert_eq!(code, runtime);
        let layout = &a["storageLayout"];
        let entry = |label: &str| {
            layout["storage"]
                .as_array()
                .unwrap()
                .iter()
                .find(|e| e["label"] == label)
                .unwrap_or_else(|| panic!("{label}"))
        };
        let slot = |label: &str| entry(label)["slot"].as_str().unwrap().parse::<u64>().unwrap();
        // The bytes of a word that the layout assigns to a value of type `ty` at `offset`, counted from the low end.
        let part = |word: [u8; 32], ty: &Value, offset: u64| -> String {
            let bytes: usize =
                layout["types"][ty.as_str().unwrap()]["numberOfBytes"].as_str().unwrap().parse().unwrap();
            let end = 32 - offset as usize;
            hex::encode(&word[end - bytes..end])
        };
        for (label, want) in [
            ("flag", "01"),
            ("small", "000000000000004d"),
            ("signed", "fffe"),
            ("tag", "11223344"),
            ("owner", &"a1".repeat(20)),
            ("mode", "02"),
        ] {
            let (e, word) = (entry(label), node.storage_at(&at, slot(label)).unwrap());
            assert_eq!(part(word, &e["type"], e["offset"].as_u64().unwrap()), want, "{profile}: {label}");
        }
        let tag = [&[0x11, 0x22, 0x33, 0x44][..], &[0; 28]].concat();
        for (label, key, want) in
            [("byTag", tag, "09".to_owned()), ("tags", holder.word().to_vec(), format!("55667788{}", "0".repeat(56)))]
        {
            let e = entry(label);
            let preimage = [key, [vec![0; 24], slot(label).to_be_bytes().to_vec()].concat()].concat();
            let word = node.storage_word(&at, &keccak256(&preimage)).unwrap();
            let value = &layout["types"][e["type"].as_str().unwrap()]["value"];
            assert_eq!(part(word, value, 0), want, "{profile}: {label}");
        }
        // solc describes the same types the same way. It has no enum here, and one's identifier holds an AST number.
        let mut types = layout["types"].as_object().unwrap().clone();
        let mode = json!({ "encoding": "inplace", "label": "enum Mode", "numberOfBytes": "1" });
        assert_eq!(types.remove("t_enum(Mode)"), Some(mode));
        assert_eq!(Value::Object(types), solidity["types"], "{profile}");

        let interface = run(&anvil.with_file_name("cast"), tmp.path(), &["interface", file.to_str().unwrap()]);
        for line in [
            "event Tagged(address indexed who, bytes4 tag);",
            "function tagOf(address who) external view returns (bytes4);",
        ] {
            assert!(interface.contains(line), "{interface}");
        }
        // A program's own source is no CONTRACT, so it is refused rather than mapped to nothing.
        let source = tmp.path().join("words/contract.barchan");
        let err = foundry_artifact(&dir, &tmp.path().join("no.json"), &solc, &["--source", source.to_str().unwrap()]);
        assert!(err.unwrap_err().contains("--source, which takes a CONTRACT, does not apply"));
        assert!(!tmp.path().join("no.json").exists());
    }
}

/// A program whose storage has contract types and a slot of its own choice, and that takes value, answers calls
/// without an entry point and creates a contract.
const PORT: &str = "import { Berth, IPeer } from \"berth.barchan\";
contract Port {
    storage count: uint256;
    storage peers: IPeer => uint256;
    storage peer: IPeer;
    storage chosen: IPeer at SLOT;
    event Received(value: uint256);
    event Other(size: uint256);
    fn deposit(to: IPeer) external payable { count += msg.value; peer = to; peers[to] += msg.value; }
    fn total() external view -> uint256 { return count; }
    fn open() external payable -> Berth { return new Berth{value: msg.value}(caller); }
    receive() external payable { emit Received(msg.value); }
    fallback(input: bytes) external payable -> bytes { emit Other(input.length); return input; }
}
";
const BERTH: &str = "interface IPeer { fn get() external view -> uint256; }
contract Berth {
    storage owner: address;
    storage peer: IPeer at 5;
    error Closed(who: address);
    constructor(first: address) payable { owner = first; }
    fn who() external view -> address { require(owner != address(0), Closed(caller)); return owner; }
}
";
const SLOT: &str = "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc";
/// The storage of `Port` in Solidity. Its `layout at` moves every field, so the chosen one is in a contract alone.
const SOLIDITY_PORT: &str = "// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
interface IPeer {}
contract Port { uint256 count; mapping(IPeer => uint256) peers; IPeer peer; }
contract Chosen layout at SLOT { IPeer chosen; }
contract Berth { address owner; }
contract BerthPeer layout at 5 { IPeer peer; }
";

/// `layout`'s entries as label, slot, offset and type, and its types, without solc's AST numbers.
fn described(layout: &Value) -> (Vec<Value>, Value) {
    let text = layout.to_string();
    let (mut plain, mut rest) = (String::new(), text.as_str());
    while let Some((before, after)) = rest.split_once("t_contract(IPeer)") {
        plain += before;
        plain += "t_contract(IPeer)";
        rest = after.trim_start_matches(|c: char| c.is_ascii_digit());
    }
    let layout: Value = serde_json::from_str(&(plain + rest)).unwrap();
    let entries = layout["storage"].as_array().unwrap().iter();
    let entries = entries.map(|e| json!([e["label"], e["slot"], e["offset"], e["type"]])).collect();
    (entries, layout["types"].clone())
}

/// solc's `storageLayout`s for the contracts of `text`, joined as if one contract had all the fields.
fn solc_layouts(solc: &Path, tmp: &Path, text: &str, contracts: &[&str]) -> (Vec<Value>, Value) {
    std::fs::write(tmp.join("Port.sol"), text).unwrap();
    let args = ["--combined-json", "storage-layout", "Port.sol"];
    let out = Command::new(solc).args(args).current_dir(tmp).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let all: Value = serde_json::from_slice(&out.stdout).unwrap();
    let (mut entries, mut types) = (vec![], json!({}));
    for contract in contracts {
        let (more, their) = described(&all["contracts"][format!("Port.sol:{contract}")]["storage-layout"]);
        entries.extend(more);
        types.as_object_mut().unwrap().extend(their.as_object().unwrap().clone());
    }
    (entries, types)
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_program_that_takes_value_and_creates_a_contract_has_a_whole_artifact() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    let text = PORT.replace("SLOT", SLOT);
    let solidity = SOLIDITY_PORT.replace("SLOT", SLOT);
    std::fs::create_dir(tmp.path().join("port")).unwrap();
    std::fs::write(tmp.path().join("port/berth.barchan"), BERTH).unwrap();
    for profile in Profile::ALL {
        let dir = built_program(tmp.path(), &solc, profile, "port", &text);
        let (a, _) = foundry_artifact(&dir, &tmp.path().join(format!("port-{profile}.json")), &solc, &[]).unwrap();
        assert_eq!(described(&a["storageLayout"]), solc_layouts(&solc, tmp.path(), &solidity, &["Port", "Chosen"]));
        let id = |signature: &str| hex::encode(barchan::oracle::selector(signature));
        let ids = |names: &[&str]| Value::Object(names.iter().map(|n| ((*n).to_owned(), id(n).into())).collect());
        assert_eq!(a["methodIdentifiers"], ids(&["deposit(address)", "total()", "open()"]));

        let [berth] = a["children"].as_array().unwrap().as_slice() else { panic!("{}", a["children"]) };
        assert_eq!(berth["contractName"], "Berth");
        assert_eq!(berth["methodIdentifiers"], ids(&["who()"]));
        assert_eq!(berth["children"], json!([]));
        let expected = solc_layouts(&solc, tmp.path(), &solidity, &["Berth", "BerthPeer"]);
        assert_eq!(described(&berth["storageLayout"]), expected);
        let kinds: Vec<&Value> = berth["abi"].as_array().unwrap().iter().map(|e| &e["type"]).collect();
        // An error comes before a function, as in solc's output.
        assert_eq!(kinds, ["error", "function", "constructor"]);

        // The logs of `receive` and of `fallback` and the creation lead to the published Yul. The map ends where the
        // instructions do, before the code of `Berth`.
        let yul = std::fs::read_to_string(dir.join("port.yul")).unwrap();
        let runtime = hex_field(&a["deployedBytecode"]["object"]);
        let map = decode(a["deployedBytecode"]["sourceMap"].as_str().unwrap());
        let end = instructions(&runtime)[map.len()];
        assert_eq!(runtime[end], 0xfe, "{profile}");
        let who = barchan::oracle::selector("who()");
        assert!(runtime[end..].windows(4).any(|w| w == who), "{profile}: what follows is `Berth`");
        assert!(!runtime[..end].windows(4).any(|w| w == who), "{profile}: `Port` never uses this selector");
        let creates = mapped(&yul, &runtime, &map, 0xf0);
        assert!(creates.len() == 1 && creates[0].contains("create("), "{profile}: {creates:?}");
        let logs = mapped(&yul, &runtime, &map, 0xa1);
        assert!(logs.len() == 2 && logs.iter().all(|l| l.starts_with("log1(")), "{profile}: {logs:?}");
    }
}

/// The places of the immutables are where the published runtime has the word that solc's `PUSH32` before it loads, and
/// the maps still cover the code. A constructor that creates a contract makes solc compile the runtime on its own.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn an_artifact_says_where_the_immutables_are() {
    let (solc, _) = tools();
    let tmp = TempDir::new().unwrap();
    let child = "contract Kid { immutable public n: uint8; constructor(v: uint8) { n = v; } }";
    std::fs::create_dir(tmp.path().join("root")).unwrap();
    std::fs::write(tmp.path().join("root/kid.barchan"), child).unwrap();
    for profile in Profile::ALL {
        for creates in ["", "let _kid = new Kid(3);"] {
            let text = format!(
                "import {{ Kid }} from \"kid.barchan\";
                 contract Root {{
                     immutable public owner: address;
                     immutable fee: uint256;
                     storage last: Kid;
                     constructor(f: uint256) {{ owner = caller; fee = f; {creates} }}
                     fn make() external -> uint256 {{ last = new Kid(4); return fee; }}
                 }}"
            );
            let dir = built_program(tmp.path(), &solc, profile, "root", &text);
            let (a, _) = foundry_artifact(&dir, &tmp.path().join("root.json"), &solc, &[]).unwrap();
            let references = &a["deployedBytecode"]["immutableReferences"];
            let manifest: Value =
                serde_json::from_str(&std::fs::read_to_string(dir.join("build.json")).unwrap()).unwrap();
            assert_eq!(*references, manifest["immutableReferences"], "{profile}: {creates}");
            let code = hex_field(&a["deployedBytecode"]["object"]);
            let starts = instructions(&code);
            for name in ["Root.owner", "Root.fee"] {
                let places = references[name].as_array().unwrap();
                assert!(!places.is_empty(), "{profile}: {name}");
                for place in places {
                    let start = place["start"].as_u64().unwrap() as usize;
                    assert_eq!((&place["length"], code[start - 1]), (&json!(32), 0x7f));
                    assert!(starts.contains(&(start - 1)) && code[start..start + 32] == [0; 32], "{profile}: {name}");
                }
            }
            assert_eq!(references.as_object().unwrap().len(), 2, "the child's are in its own code");
            let map = decode(a["deployedBytecode"]["sourceMap"].as_str().unwrap());
            let yul = std::fs::read_to_string(dir.join("root.yul")).unwrap();
            assert!(map.iter().all(|(start, len, source, _)| *source != 0 || start + len <= yul.len() as i64));
            let creates_one = mapped(&yul, &code, &map, 0xf0);
            assert!(creates_one.len() == 1 && creates_one[0].contains("create("), "{profile}: {creates_one:?}");
            assert!(!a["storageLayout"].to_string().contains("owner"), "an immutable has no slot");
        }
    }
}

/// The Solidity type of an ABI parameter, with a tuple's components written out.
fn spelled(param: &Value) -> String {
    let ty = param["type"].as_str().unwrap();
    match ty.strip_prefix("tuple") {
        Some(dimensions) => format!("{}{dimensions}", listed(&param["components"])),
        None => ty.to_owned(),
    }
}

fn listed(params: &Value) -> String {
    format!("({})", params.as_array().unwrap().iter().map(spelled).collect::<Vec<_>>().join(","))
}

/// Cast knows the contract only through its published artifact. It encodes the arguments and decodes the results, the
/// event and the error of dynamic, nested and compound types.
#[test]
#[ignore = "needs the pinned solc, Anvil and Cast"]
fn cast_reads_compound_values_through_the_published_abi() {
    let (solc, anvil) = tools();
    let tmp = TempDir::new().unwrap();
    let cast = |args: &[&str]| run(&anvil.with_file_name("cast"), tmp.path(), args);
    let source = std::fs::read_to_string("compat/cases/tooling/abi-dynamic-shapes.barchan").unwrap();
    let node = Node::start(&anvil).unwrap();
    let rows = r#"[("zoë", [1, 18446744073709551615], 0x000102, 0x00ff), ("", [], 0xffffff, 0x)]"#;
    for profile in Profile::ALL {
        let dir = built_program(tmp.path(), &solc, profile, "dynamic", &source);
        let (a, _) = foundry_artifact(&dir, &tmp.path().join(format!("{profile}.json")), &solc, &[]).unwrap();
        let entry = |kind: &str, name: &str| {
            let mut all = a["abi"].as_array().unwrap().iter();
            // A constructor has no name.
            all.find(|e| e["type"] == kind && e["name"].as_str().unwrap_or_default() == name).unwrap()
        };
        let signature = |kind: &str, name: &str| format!("{name}{}", listed(&entry(kind, name)["inputs"]));

        let row = r#"("first", [7], 0xabcdef, 0x)"#;
        let given = ["0x0001", "Grüße", "[3,4]", row];
        let args =
            cast(&[&["abi-encode", &format!("f{}", listed(&entry("constructor", "")["inputs"]))][..], &given].concat());
        let creation = [hex_field(&a["bytecode"]["object"]), hex_field(&json!(args.trim()))].concat();
        let (at, _) = node.deploy(&creation).unwrap();

        let call = |name: &str, args: &[&str]| -> Vec<String> {
            let to = format!("{}{}", signature("function", name), listed(&entry("function", name)["outputs"]));
            let shown = cast(&[&["call", "--rpc-url", node.url(), &at, &to][..], args].concat());
            shown.lines().map(str::to_owned).collect()
        };
        assert_eq!(call("state", &[]), ["0x0001", "\"Grüße\"", "[3, 4]", row], "{profile}");
        let reversed = r#"[("", [], 0xffffff, 0x), ("zoë", [1, 18446744073709551615 [1.844e19]], 0x000102, 0x00ff)]"#;
        assert_eq!(call("rows", &[rows]), [reversed], "{profile}");
        assert_eq!(call("nested", &["[[1],[],[2,3]]", "[0x,0x00]"]), ["[0x, 0x00]", "[[1], [], [2, 3]]"], "{profile}");

        let fire = cast(&["calldata", &signature("function", "fire"), rows, "[0x,0x0102]"]);
        let mined = node.transact(&at, &hex_field(&json!(fire.trim())), 0).unwrap();
        let [log] = &mined.logs[..] else { panic!("{:?}", mined.logs) };
        let event = signature("event", "Seen");
        assert_eq!(event, "Seen((string,uint64[],bytes3,bytes)[],bytes[])", "what the Solidity source declares");
        assert_eq!(cast(&["sig-event", &event]).trim(), format!("0x{}", hex::encode(log.topics[0])));
        let data = format!("0x{}", hex::encode(&log.data));
        let plain = rows.replace("18446744073709551615", "18446744073709551615 [1.844e19]");
        let seen = cast(&["decode-event", "--sig", &event, &data]);
        assert_eq!(seen.lines().collect::<Vec<_>>(), [plain.as_str(), "[0x, 0x0102]"], "{profile}");

        let refuse = cast(&["calldata", &signature("function", "refuse"), rows, "no"]);
        let refused = node.call_batch(&at, &[(&hex_field(&json!(refuse.trim())), 0)]).unwrap().remove(0);
        let Outcome::Reverted(data) = refused else { panic!("{refused:?}") };
        let error = signature("error", "Unwanted");
        assert_eq!(error, "Unwanted((string,uint64[],bytes3,bytes)[],string)", "what the Solidity source declares");
        let shown = cast(&["decode-error", "--sig", &error, &format!("0x{}", hex::encode(data))]);
        assert_eq!(shown.lines().collect::<Vec<_>>(), [plain.as_str(), "\"no\""], "{profile}");
    }
}

//! RFC 0031: `barchan debug`. A failure is traced to the expression that caused it in both solc profiles, each cause is
//! told from the others, code without a source line is called that, and a build or a source that is not of what ran is
//! refused.
//!
//! No expected place comes from a map: `place` finds the expression's text in the source. The tests need the pinned solc,
//! Anvil and Forge (`BARCHAN_SOLC`, `BARCHAN_ANVIL`, `BARCHAN_FORGE`).

mod common;

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use barchan::artifacts::{self, Options, sha256_hex};
use barchan::codegen::abi::selector;
use barchan::debug::report::{Entry, Failure, Place, Report};
use barchan::debug::{self, Input, TRACE_FILE};
use barchan::mir::export;
use barchan::tools::anvil::{Node, rpc_result};
use barchan::tools::solc::Profile;
use barchan::wrapper::Wrapper;
use common::repo;
use common::workspace::{Workspace, publish_batch_with};

/// Runs the CLI with `--format json`, and returns its exit code and envelope.
fn cli(arguments: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_barchan")).args(["--format", "json"]).args(arguments).output().unwrap();
    let json = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
    (out.status.code().unwrap(), json)
}

/// A standalone project with one artifact directory per profile inside it.
struct Project {
    dir: PathBuf,
    name: String,
}

impl Project {
    fn new(root: &Path, name: &str, files: &[(&str, &str)]) -> Project {
        let project = Project { dir: root.join(name), name: name.to_owned() };
        fs::create_dir_all(&project.dir).unwrap();
        let manifest = json!({ "schema": "barchan.project/1", "name": name, "functions": [] });
        fs::write(project.dir.join("barchan.json"), manifest.to_string()).unwrap();
        for (file, text) in files {
            fs::write(project.dir.join(file), text).unwrap();
        }
        for profile in Profile::ALL {
            project.build(profile);
        }
        project
    }

    /// The project `name` of examples/foundry-nested-debug.
    fn nested(root: &Path, name: &str) -> Project {
        let from = repo("examples/foundry-nested-debug").join(name);
        let files: Vec<(String, String)> = ["contract.barchan", "fees.barchan"]
            .into_iter()
            .filter_map(|f| Some((f.to_owned(), fs::read_to_string(from.join(f)).ok()?)))
            .collect();
        let files: Vec<(&str, &str)> = files.iter().map(|(f, t)| (f.as_str(), t.as_str())).collect();
        Project::new(root, name, &files)
    }

    fn lab(root: &Path) -> Project {
        let (lab, parts) = (include_str!("debug/lab.barchan"), include_str!("debug/parts.barchan"));
        Project::new(root, "lab", &[("contract.barchan", lab), ("parts.barchan", parts)])
    }

    fn merged(root: &Path) -> Project {
        let (merged, kid) = (include_str!("debug/merged.barchan"), include_str!("debug/kid.barchan"));
        Project::new(root, "merged", &[("contract.barchan", merged), ("kid.barchan", kid)])
    }

    fn paths(root: &Path) -> Project {
        let (paths, never) = (include_str!("debug/paths.barchan"), include_str!("debug/never.barchan"));
        Project::new(root, "paths", &[("contract.barchan", paths), ("never.barchan", never)])
    }

    fn build(&self, profile: Profile) {
        let out = self.dir.join("out").join(profile.name());
        let (dir, out) = (self.dir.to_str().unwrap(), out.to_str().unwrap());
        let (code, report) = cli(&["build", dir, "--out", out, "--profile", profile.name()]);
        assert_eq!(code, 0, "{report:#}");
    }

    fn artifact(&self, profile: Profile) -> PathBuf {
        self.dir.join("out").join(profile.name()).join(&self.name)
    }

    fn source(&self, path: &str) -> String {
        fs::read_to_string(self.dir.join(path)).unwrap()
    }

    fn creation(&self, profile: Profile) -> Vec<u8> {
        let text = fs::read_to_string(self.artifact(profile).join("creation.hex")).unwrap();
        hex::decode(text.trim().trim_start_matches("0x")).unwrap()
    }
}

/// `file:line:column text` of `expression`, which is once on the line of `text` that holds `line`.
fn place(file: &str, text: &str, line: &str, expression: &str) -> String {
    let mut lines = text.lines().enumerate().filter(|(_, l)| l.contains(line));
    let (Some((number, found)), None) = (lines.next(), lines.next()) else {
        panic!("{file}: `{line}` is not one line")
    };
    let from = found.find(line).unwrap();
    let at = from + found[from..].find(expression).unwrap_or_else(|| panic!("{found}: no `{expression}`"));
    format!("{file}:{}:{} {expression}", number + 1, found[..at].chars().count() + 1)
}

/// A place as `place` writes it, or its precision for code without one.
fn shown(place: &Place) -> String {
    let Some(path) = &place.path else { return place.precision.to_owned() };
    assert_eq!(place.end_line, place.line, "{place:?}");
    let line = place.excerpt.as_ref().unwrap().chars();
    let text: String = line.take(place.end_column - 1).skip(place.column - 1).collect();
    format!("{path}:{}:{} {text}", place.line, place.column)
}

fn entry(report: &Report, e: &Entry) -> String {
    let contract = report.frames[e.frame].contract.as_deref().unwrap_or("?");
    let at = match &e.place {
        Some(place) => shown(place),
        None if e.candidates.is_empty() => "unknown".to_owned(),
        None => e.candidates.iter().map(shown).collect::<Vec<_>>().join(" | "),
    };
    format!("{contract} {at}")
}

fn stack(report: &Report, failure: &Failure) -> Vec<String> {
    failure.stack.iter().map(|e| entry(report, e)).collect()
}

fn values(failure: &Failure) -> Vec<String> {
    failure.values.iter().map(|v| format!("{} {}", v.name, v.value)).collect()
}

fn word(n: u128) -> String {
    format!("{n:064x}")
}

fn address(a: &str) -> String {
    format!("{:0>64}", a.trim_start_matches("0x"))
}

fn call(signature: &str, words: &[String]) -> String {
    format!("0x{}{}", hex::encode(selector(signature)), words.concat())
}

/// Mines a transaction that may fail, and returns its hash. `to` is `None` for a creation.
fn send(node: &Node, to: Option<&str>, data: &str, fields: Value) -> String {
    let rpc = |method: &str, params: Value| rpc_result(node.url(), method, params).unwrap();
    let mut tx = json!({ "from": rpc("eth_accounts", json!([]))[0], "gas": "0x200000", "data": data });
    if let Some(to) = to {
        tx["to"] = to.into();
    }
    tx.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
    let hash = rpc("eth_sendTransaction", json!([tx])).as_str().unwrap().to_owned();
    rpc("evm_mine", json!([]));
    hash
}

fn start() -> Node {
    Node::start(&common::tools().1).unwrap()
}

fn deploy(node: &Node, code: &[u8]) -> String {
    node.deploy(code).unwrap().0
}

fn input(node: &Node, hash: &str) -> Input {
    Input::Transaction { rpc_url: node.url().to_owned(), hash: hash.to_owned() }
}

fn explain(input: &Input, artifacts: &[PathBuf]) -> Report {
    debug::run(input, artifacts, &[], &common::tools().0).unwrap()
}

/// Code that answers a call with a single byte, and code that halts.
const SHORT: &str = "60005f5360015ff3";
const HALTS: &str = "60fe5f5360015ff3";

/// The lab on a node, beside callees that no artifact is of.
struct Lab {
    node: Node,
    profile: Profile,
    artifact: PathBuf,
    at: String,
    short: String,
    halts: String,
    /// The accounts' address, which the lab sees as `caller`.
    caller: String,
}

/// What `report` says of a failure: its cause, stack, values and decoded revert data.
type Told = (String, Vec<String>, Vec<String>, Option<String>);

fn told(report: &Report) -> Told {
    let f = report.failure.as_ref().unwrap_or_else(|| panic!("nothing failed: {}", report.text()));
    let decoded = f.revert_data.as_ref().and_then(|d| d.decoded.clone());
    (f.cause.clone(), stack(report, f), values(f), decoded)
}

impl Lab {
    fn start(project: &Project, profile: Profile) -> Lab {
        let node = start();
        let hex = |code: &str| deploy(&node, &hex::decode(code).unwrap());
        let (at, short, halts) = (deploy(&node, &project.creation(profile)), hex(SHORT), hex(HALTS));
        let accounts = rpc_result(node.url(), "eth_accounts", json!([])).unwrap();
        let caller = accounts[0].as_str().unwrap().to_lowercase();
        Lab { profile, artifact: project.artifact(profile), at, short, halts, caller, node }
    }

    fn run(&self, signature: &str, words: &[String], fields: Value) -> Report {
        let hash = send(&self.node, Some(&self.at), &call(signature, words), fields);
        explain(&input(&self.node, &hash), std::slice::from_ref(&self.artifact))
    }

    /// Calls `signature`, which must fail for `cause` at the places `at`, the callee's last.
    fn fails(
        &self,
        signature: &str,
        words: &[String],
        cause: &str,
        at: &[String],
        values: &[&str],
        data: Option<&str>,
    ) {
        let report = self.run(signature, words, json!({}));
        let want =
            (cause.to_owned(), at.to_vec(), values.iter().map(|v| (*v).to_owned()).collect(), data.map(str::to_owned));
        assert_eq!(told(&report), want, "{} {signature} {words:?}\n{}", self.profile, report.text());
        assert!(report.caught.is_empty() && !report.warnings.iter().any(|w| w.contains("no frame ran")));
    }
}

/// The place of `expression` on the line of the lab's contract that declares `line`.
fn lab(line: &str, expression: &str) -> String {
    format!("lab {}", place("contract.barchan", include_str!("debug/lab.barchan"), line, expression))
}

fn parts(contract: &str, line: &str, expression: &str) -> String {
    format!("{contract} {}", place("parts.barchan", include_str!("debug/parts.barchan"), line, expression))
}

fn numbers(n: &[u128]) -> Vec<String> {
    n.iter().map(|n| word(*n)).collect()
}

const PANIC_11: Option<&str> = Some("Panic(0x11)");
const EMPTY: Option<&str> = Some("no data");

/// Every way that the lab can fail by itself.
fn its_own_failures(profile: Profile) {
    let tmp = tempfile::tempdir().unwrap();
    let on = Lab::start(&Project::lab(tmp.path()), profile);
    let w = numbers;
    let (max, lowest) = ("f".repeat(64), format!("8{}", "0".repeat(63)));
    // The function's line and its call; the expression; the rest.
    let one = |signature: &str, words: &[String], cause, expression, values: &[&str], data| {
        let line = format!("fn {}(", signature.split('(').next().unwrap());
        on.fails(signature, words, cause, &[lab(&line, expression)], values, data);
    };
    one("adds(uint256,uint256)", &[max.clone(), word(1)], "arithmetic", "a + b", &[], PANIC_11);
    one("adds_small(uint8,uint8)", &w(&[250, 3]), "arithmetic", "a + b * 2", &[], PANIC_11);
    one("adds_small(uint8,uint8)", &w(&[1, 200]), "arithmetic", "b * 2", &[], PANIC_11);
    one("signed(int256,int256)", &[lowest.clone(), word(1)], "arithmetic", "a - b", &[], PANIC_11);
    one("multiplies(uint256,uint256)", &[max.clone(), word(2)], "arithmetic", "a * b", &[], PANIC_11);
    one("divides(uint256,uint256)", &w(&[5, 0]), "divisor", "a / b", &[], Some("Panic(0x12)"));
    one("remains(uint256,uint256)", &w(&[5, 0]), "divisor", "a % b", &[], Some("Panic(0x12)"));
    one("negates(int256)", &[lowest], "arithmetic", "-a", &[], PANIC_11);
    one("compound(uint256)", &w(&[1]), "arithmetic", "total -= by;", &["left 0", "right 1"], PANIC_11);
    one("stored_index(uint256)", &w(&[0]), "index", "list[i]", &[], Some("Panic(0x32)"));
    one("pops()", &[], "empty_pop", "list.pop();", &[], Some("Panic(0x31)"));
    one("mode(uint256)", &w(&[2]), "conversion", "Mode(n)", &[], Some("Panic(0x21)"));
    one("requires(uint256,uint256)", &w(&[2, 2]), "require", "require(a < b);", &["left 2", "right 2"], EMPTY);
    let text = Some("Error(\"a is not one\")");
    one("requires_text(uint256)", &w(&[2]), "revert", "require(a == 1, \"a is not one\");", &[], text);
    let refused = |n| format!("Refused(who: {}, amount: {n})", on.caller);
    let (error, reverted) = (refused(3), refused(77));
    one("requires_error(uint256)", &w(&[3]), "revert", "require(a > 3, Refused(caller, a));", &[], Some(&error));
    one("asserts(uint256)", &w(&[9]), "assert", "assert(a != 9);", &["left 9", "right 9"], Some("Panic(0x01)"));
    one("reverts(uint256)", &w(&[4]), "revert", "revert Refused(caller, 77);", &[], Some(&reverted));
    one("reverts_text()", &[], "revert", "revert(\"never\");", &[], Some("Error(\"never\")"));
    one("reverts_empty(uint256)", &w(&[6]), "revert", "revert();", &[], EMPTY);
    let decode = "abi.decode(data, uint256)";
    one("word(bytes)", &[word(32), word(1), max.clone()], "decoding", decode, &[], EMPTY);

    // An expression below the line that declares its function.
    let inner = |signature: &str, words: &[String], cause, line, expression, values: &[&str], data| {
        on.fails(signature, words, cause, &[lab(line, expression)], values, data);
    };
    let chain = "chain(uint256,uint256,uint256)";
    inner(chain, &w(&[5, 6, 0]), "arithmetic", "let first", "a - b", &["left 5", "right 6"], PANIC_11);
    inner(chain, &w(&[6, 5, 2]), "arithmetic", "let second", "first - d", &["left 1", "right 2"], PANIC_11);
    inner(chain, &w(&[7, 5, 1]), "arithmetic", "return second", "second - 5", &["left 1", "right 5"], PANIC_11);
    // 10 − 0 − 3 − 6 − 9
    inner("loops(uint256)", &w(&[4]), "arithmetic", "for i in", "left -= i * 3;", &["left 1", "right 9"], PANIC_11);
    let index = &["index 3", "length 3"];
    inner("fixed_index(uint256)", &w(&[3]), "index", "return xs", "xs[i]", index, Some("Panic(0x32)"));
    let memory = "memory_index(uint256,uint256)";
    inner(memory, &w(&[2, 2]), "index", "return ys", "ys[i]", &[], Some("Panic(0x32)"));
    inner(memory, &[max.clone(), word(2)], "memory", "let ys", "[7; n]", &[], Some("Panic(0x41)"));

    // `Steps.outer(9, 8)` asks for 8 − 9 in another file.
    let steps = [
        lab("fn imported", "Steps.outer(a, b)"),
        parts("lab", "fn outer", "inner(b, a)"),
        parts("lab", "fn inner", "big - less"),
    ];
    on.fails("imported(uint256,uint256)", &w(&[9, 8]), "arithmetic", &steps, &["left 8", "right 9"], PANIC_11);

    // The compiler's own checks: the place is what needed them, and says that it is not the author's code.
    let declared = "fn adds(a: uint256, b: uint256) external pure -> uint256 { return a + b; }";
    one("adds(uint256,uint256)", &w(&[1]), "argument_length", declared, &[], EMPTY);
    one("word(bytes)", &w(&[32, 100]), "argument_decoding", "data", &[], EMPTY);
    on.fails("nothing()", &[], "dispatch", &["lab generated".to_owned()], &[], EMPTY);
    let report = on.run("adds(uint256,uint256)", &w(&[1]), json!({}));
    let last = report.failure.as_ref().unwrap().stack.last().unwrap();
    assert_eq!(last.place.as_ref().unwrap().precision, "generated");
    // Neither argument may exceed a byte, and solc merges their equal checks.
    let small = "adds_small(uint8,uint8)";
    on.fails(small, &w(&[1, 256]), "argument_decoding", &[lab("b: uint8)", "b")], &[], EMPTY);
    on.fails(small, &w(&[256, 1]), "argument_decoding", &[lab("a: uint8, b: uint8", "a")], &[], EMPTY);

    let report = on.run("asserts(uint256)", &w(&[1]), json!({ "value": "0x1" }));
    assert_eq!((told(&report).0.as_str(), told(&report).1), ("call_value", vec!["lab generated".to_owned()]));
    let report = on.run("asserts(uint256)", &w(&[1]), json!({}));
    assert!(report.failure.is_none() && report.caught.is_empty() && report.frames[0].identified_by == "whole_code");
}

#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn each_failure_has_its_expression_in_the_default_profile() {
    its_own_failures(Profile::Default);
}

#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn each_failure_has_its_expression_in_the_optimized_profile() {
    its_own_failures(Profile::Optimized);
}

/// Failures of a callee, of the call itself, and of frames whose code is not the called account's own.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_failed_call_leads_to_its_callee_and_no_frame_takes_another_ones_code() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::lab(tmp.path());
    for profile in Profile::ALL {
        let on = Lab::start(&project, profile);
        let (me, short, halts) = (address(&on.at), address(&on.short), address(&on.halts));
        let number = lab("fn number(n: uint256) external pure", "100 - n");
        let below = &["left 100", "right 101"];
        let calls = "calls(address,uint256)";
        let asked = lab("fn calls(", "p.number(n)");
        on.fails(calls, &[me.clone(), word(101)], "arithmetic", &[asked.clone(), number.clone()], below, PANIC_11);
        on.fails(calls, &[short.clone(), word(1)], "external_result", std::slice::from_ref(&asked), &[], EMPTY);
        on.fails(calls, &[address("0xee"), word(1)], "external_result", std::slice::from_ref(&asked), &[], EMPTY);
        on.fails(calls, &[halts.clone(), word(1)], "unknown", &[asked, "? unknown".into()], &[], None);
        let quiet = lab("fn calls_quiet", "p.quiet(2)");
        on.fails("calls_quiet(address)", &[address("0xee")], "external_code", std::slice::from_ref(&quiet), &[], EMPTY);
        let missing = [quiet, "lab generated".to_owned()];
        on.fails("calls_quiet(address)", std::slice::from_ref(&me), "dispatch", &missing, &[], EMPTY);

        // Two equal calls: the one that failed, though the optimizer shares what follows them.
        let twice = "calls_twice(address,address)";
        let (first, second) = (lab("let one", "p.number(11)"), lab("let two", "q.number(22)"));
        on.fails(twice, &[short.clone(), me.clone()], "external_result", std::slice::from_ref(&first), &[], EMPTY);
        on.fails(twice, &[me.clone(), short.clone()], "external_result", std::slice::from_ref(&second), &[], EMPTY);
        on.fails(twice, &[halts.clone(), me.clone()], "unknown", &[first, "? unknown".into()], &[], None);
        on.fails(twice, &[me.clone(), halts.clone()], "unknown", &[second, "? unknown".into()], &[], None);

        // A failure that the caller turns into its own is the caller's.
        let own = lab("require(ok, \"the peer", "require(ok, \"the peer failed\");");
        on.fails("goes_on(address)", &[halts], "revert", &[own], &[], Some("Error(\"the peer failed\")"));

        // A delegate call runs the callee's code in the caller's account. A creation runs the child's constructor.
        let on_words = [me, word(101)];
        let stack = [lab("require(ok, reply)", "require(ok, reply);"), number];
        on.fails("delegates(address,uint256)", &on_words, "arithmetic", &stack, below, PANIC_11);
        let report = on.run("delegates(address,uint256)", &on_words, json!({}));
        assert_eq!((report.frames[1].kind.as_str(), &report.frames[1].code_address), ("delegatecall", &on.at));
        let stack = [lab("fn creates", "new Fussy(n)"), parts("Fussy", "constructor", "n - 3")];
        on.fails("creates(uint256)", &numbers(&[2]), "arithmetic", &stack, &["left 2", "right 3"], PANIC_11);
        let report = on.run("creates(uint256)", &numbers(&[2]), json!({}));
        let made = &report.frames[1];
        assert_eq!(
            (made.kind.as_str(), made.contract.as_deref(), made.function.as_deref()),
            ("create", Some("Fussy"), Some("constructor"))
        );

        // A delegate call into code that no artifact is of: neither account's artifact answers for it.
        let foreign = deploy(&on.node, &hex::decode("625f5ffd5f526003601df3").unwrap());
        let report = on.run("delegates(address,uint256)", &[address(&foreign), word(1)], json!({}));
        assert_eq!(report.frames[1].contract, None, "{}", report.text());
        assert_eq!(
            (report.frames[1].code_address.as_str(), report.frames[1].identified_by),
            (foreign.as_str(), "none")
        );
    }
}

/// The place of `expression` on the line of `debug/merged.barchan` that holds `line`.
fn merged(contract: &str, line: &str, expression: &str) -> String {
    format!("{contract} {}", place("contract.barchan", include_str!("debug/merged.barchan"), line, expression))
}

impl Lab {
    /// `debug/merged.barchan`, whose constructor took 1.
    fn merged(project: &Project, profile: Profile) -> Lab {
        Lab::made(project, profile, 1)
    }

    /// Only the contract, whose constructor took `argument`.
    fn made(project: &Project, profile: Profile, argument: u128) -> Lab {
        let node = start();
        let at = deploy(&node, &[project.creation(profile), hex::decode(word(argument)).unwrap()].concat());
        let (short, halts, caller) = Default::default();
        Lab { profile, artifact: project.artifact(profile), at, short, halts, caller, node }
    }
}

fn caught(report: &Report) -> Vec<Vec<String>> {
    report.caught.iter().map(|f| stack(report, f)).collect()
}

/// What the optimizer merges, what passed before a failure, and what a caller caught before its own.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_failure_is_never_that_of_equal_code_or_of_a_check_that_passed() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    for profile in Profile::ALL {
        let on = Lab::merged(&project, profile);
        let me = [address(&on.at)];
        let one = |signature: &str, words: &[String], cause, places: &[String], values: &[&str], data| {
            on.fails(signature, words, cause, places, values, data);
        };
        let own = |line: &str, expression: &str| [merged("merged", line, expression)];
        let below = &["left 0", "right 3"];

        // Functions with equal bodies.
        for name in ["withdraw2", "burn2"] {
            let first = own(&format!("fn {name}("), "balances[caller] -= n;");
            one(&format!("{name}(uint256)"), &numbers(&[3]), "arithmetic", &first, below, PANIC_11);
        }
        let boom = merged("merged", "fn boom() external pure", "revert Bad(9);");
        let nine = Some("Bad(n: 9)");
        for (entry, helper) in [("aa", "ext_a"), ("bb", "ext_b")] {
            let calls = merged("merged", &format!("fn {entry}("), &format!("{helper}(p)"));
            let asks = merged("merged", &format!("fn {helper}("), "p.boom()");
            one(&format!("{entry}(address)"), &me, "revert", &[calls, asks, boom.clone()], &[], nine);
        }
        one("a2(address)", &me, "revert", &[merged("merged", "fn a2(", "p.boom()"), boom], &[], nine);
        assert!(on.run("pause()", &[], json!({})).failure.is_none());
        for name in ["adds", "takes"] {
            let check = own(&format!("fn {name}("), "require(paused == 0, Paused());");
            one(&format!("{name}(uint256)"), &numbers(&[1]), "revert", &check, &[], Some("Paused()"));
        }

        // A check that passed is not the failure after it.
        one("flag(bool)", &numbers(&[1]), "revert", &own("fn flag(", "revert();"), &[], EMPTY);
        one("passes(uint256,uint256)", &numbers(&[1, 2]), "revert", &own("fn passes(", "revert();"), &[], EMPTY);
        let compared = &["left 2", "right 1"];
        let check = own("fn passes(", "require(c < a);");
        one("passes(uint256,uint256)", &numbers(&[2, 1]), "require", &check, compared, EMPTY);
        let third = own("require(a < b + 3);", "require(a < b + 3);");
        let three = "three(uint256,uint256,uint256)";
        one(three, &numbers(&[3, 0, 0]), "require", &third, &["left 3", "right 3"], EMPTY);
        one("two(uint256)", &numbers(&[2]), "revert", &own("fn two(", "revert Closed();"), &[], Some("Closed()"));
        let first = own("fn two(", "revert Numbered(1);");
        one("two(uint256)", &numbers(&[1]), "revert", &first, &[], Some("Numbered(n: 1)"));

        // Both divisions fail alike. The language takes the first one and the code the other, so both are named.
        let report = on.run("alike(uint256,uint256)", &numbers(&[1, 0]), json!({}));
        let last = report.failure.as_ref().unwrap().stack.last().unwrap();
        let both: BTreeSet<String> = last.candidates.iter().map(shown).collect();
        let each = ["(a / b)", "(1 / b)"].map(|e| own("fn alike(", e)[0].trim_start_matches("merged ").to_owned());
        assert_eq!((last.place.is_none(), both), (true, BTreeSet::from(each)), "{}", report.text());
        assert!(report.text().contains("ambiguous: one of these 2 places"));

        // An error of the caller's own, equal to the one that it caught, and one that it passes on.
        let bad = merged("merged", "fn bad(n: uint256) external pure", "revert Bad(n);");
        let shut = merged("merged", "fn shut() external pure", "revert Closed();");
        for (name, own_error, theirs, data) in
            [("again", "revert Bad(3);", &bad, "Bad(n: 3)"), ("low", "revert Closed();", &shut, "Closed()")]
        {
            let report = on.run(&format!("{name}(address)"), &me, json!({}));
            let line = if name == "low" { "if total == 0" } else { "fn again(" };
            let want = ("revert".to_owned(), own(line, own_error).to_vec(), vec![], Some(data.to_owned()));
            assert_eq!((told(&report), caught(&report)), (want, vec![vec![theirs.clone()]]), "{}", report.text());
        }
        let on_line = merged("merged", "fn on(", "revert(data);");
        one("on(address)", &me, "revert", &[on_line, bad.clone()], &[], Some("Bad(n: 3)"));

        // Callers that no artifact is of. The first calls and then reverts with a byte of its own, and the second with
        // what the callee gave.
        for (end, passes_on) in [("602a5f5360015ffd", false), ("3d5f5f3e3d5ffd", true)] {
            let runtime = hex::decode(format!("6020360360205f375f5f602036035f5f5f355af150{end}")).unwrap();
            let size = runtime.len() as u8;
            let caller =
                deploy(&on.node, &[&[0x60, size, 0x80, 0x60, 9, 0x5f, 0x39, 0x5f, 0xf3], &runtime[..]].concat());
            let input_data = format!("0x{}{}", me[0], call("bad(uint256)", &numbers(&[3])).trim_start_matches("0x"));
            let hash = send(&on.node, Some(&caller), &input_data, json!({}));
            let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
            let (cause, lines, ..) = told(&report);
            if passes_on {
                assert_eq!((cause.as_str(), lines), ("revert", vec!["? unknown".to_owned(), bad.clone()]));
                assert!(report.caught.is_empty());
            } else {
                assert_eq!((cause.as_str(), lines), ("unknown", vec!["? unknown".to_owned()]), "{}", report.text());
                assert_eq!(caught(&report), [vec![bad.clone()]]);
            }
            assert!(!report.failure.as_ref().unwrap().stack[0].assumed);
        }

        // This one ignores the callee's failure and then fails by itself. Neither gives data, so the trace is the same as
        // for one that passes the failure on. The report says that it does not know.
        let mut runtime = hex::decode(format!(
            "63{}5f525f5f6024601c5f73{}5af1505f5ffd",
            hex::encode(selector("flag(bool)")),
            &on.at[2..]
        ))
        .unwrap();
        runtime.insert(0, 0x5b);
        let size = runtime.len() as u8;
        let caller = deploy(&on.node, &[&[0x60, size, 0x80, 0x60, 9, 0x5f, 0x39, 0x5f, 0xf3], &runtime[..]].concat());
        let hash = send(&on.node, Some(&caller), "0x", json!({}));
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        let flag = merged("merged", "fn flag(", "revert();");
        assert_eq!(told(&report).1, ["? unknown".to_owned(), flag], "{}", report.text());
        let first = &serde_json::to_value(&report).unwrap()["failure"]["stack"][0];
        assert_eq!((&first["kind"], &first["assumed"]), (&json!("call"), &json!(true)), "{first}");
        assert!(report.text().contains("only assumed to be the callee's"), "{}", report.text());
    }
}

/// The places on the last line of `failure`'s stack, and whether it is certain.
fn ends(failure: &Failure) -> (BTreeSet<String>, bool) {
    let last = failure.stack.last().unwrap();
    (last.candidates.iter().chain(&last.place).map(shown).collect(), last.place.is_some())
}

fn path(line: &str, expression: &str) -> String {
    place("contract.barchan", include_str!("debug/paths.barchan"), line, expression)
}

/// The second run follows what the trace shows and leaves open what it does not.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_second_run_follows_what_the_trace_shows_and_nothing_else() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::paths(tmp.path());
    let check = |n: u128| {
        let text = include_str!("debug/paths.barchan");
        let line = text.lines().find(|l| l.contains(&format!("== {n});"))).unwrap();
        let from = line.rfind("require(").unwrap();
        let expression = &line[from..from + line[from..].find(';').unwrap() + 1];
        path(expression, expression)
    };
    for profile in Profile::ALL {
        let on = Lab::made(&project, profile, 4);
        // `s` is 0 again before each call.
        let run = |signature: &str, words: &[u128]| {
            on.node.set_storage_at(&on.at, 0, [0; 32]).unwrap();
            let report = on.run(signature, &numbers(words), json!({}));
            let failure = report.failure.clone().unwrap_or_else(|| panic!("{profile} {signature}: {}", report.text()));
            (report, failure)
        };
        let certain = |signature: &str, words: &[u128], want: String| {
            let (report, failure) = run(signature, words);
            assert_eq!(ends(&failure), (BTreeSet::from([want]), true), "{profile} {signature}\n{}", report.text());
        };
        certain("reenters(uint256)", &[0], check(11));
        certain("overwritten(uint256)", &[0], check(21));
        certain("data(uint256)", &[0], path("revert Bad(1);", "revert Bad(1);"));
        certain("after_call(uint256)", &[0], check(42));
        certain("signs(uint256)", &[0], check(61));
        certain("continues(uint256)", &[0], check(71));
        certain("part(uint256)", &[0], path("revert(r[0..4]);", "revert(r[0..4]);"));
        // The conversion does nothing. The subtraction inside it is what failed.
        certain("casts(uint256,uint256)", &[1, 2], path("fn casts(", "a - b"));

        // The creation code lacks the runtime, which the way past the check needs.
        let never = "require(s < s - s);";
        certain("creates(uint256)", &[1], place("never.barchan", include_str!("debug/never.barchan"), never, never));

        // Two ways that end alike, of which nothing in the trace tells one.
        let either = |signature: &str, words: &[u128], want: [String; 2]| {
            let (report, failure) = run(signature, words);
            assert_eq!(ends(&failure), (BTreeSet::from(want), false), "{profile} {signature}\n{}", report.text());
            (report, failure)
        };
        either("ways(uint256)", &[0], [check(51), check(52)]);
        either("operands(uint256)", &[0], ["(7 / x)", "(1 / x)"].map(|e| path("fn operands(", e)));
        // The callee is to blame for one of these, and not for the other. So it is not blamed.
        let own = path("if gasleft() < 1000 { revert Bad(9); }", "revert Bad(9);");
        let (report, failure) = either("agrees(uint256)", &[0], [own, path("if !ok { revert(r); }", "revert(r);")]);
        assert_eq!((failure.frame, report.caught.len()), (0, 1), "{profile}\n{}", report.text());

        // A constructor's argument that either check refuses.
        for (argument, line) in [(5, "require(x != 5);"), (6, "require(s + 4 == x);")] {
            let code = format!("0x{}{}", hex::encode(project.creation(profile)), word(argument));
            let hash = send(&on.node, None, &code, json!({}));
            let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
            let found = ends(report.failure.as_ref().unwrap());
            assert_eq!(found, (BTreeSet::from([path(line, line)]), true), "{profile} {argument}\n{}", report.text());
        }
    }
}

/// A run of the way that was not taken never ends. That is no reason to leave out the one that was.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_loop_that_ran_out_of_gas_is_among_the_places() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::paths(tmp.path());
    let line = |text: &str| 1 + include_str!("debug/paths.barchan").lines().position(|l| l.contains(text)).unwrap();
    for profile in Profile::ALL {
        let on = Lab::made(&project, profile, 4);
        for (name, ran) in [("works", "t = (t *% 3)"), ("hashes", "abi.encode(t, i)")] {
            let ran = line(ran);
            let mut certain = 0;
            for gas in (60_000..60_400).step_by(80) {
                let data = call(&format!("{name}(uint256)"), &numbers(&[2]));
                let hash = send(&on.node, Some(&on.at), &data, json!({ "gas": format!("{gas:#x}") }));
                let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
                let last = report.failure.as_ref().unwrap().stack.last().unwrap();
                let mut places = last.candidates.iter().chain(&last.place);
                assert!(places.any(|p| p.line == ran), "{profile} {name} {gas}\n{}", report.text());
                certain += usize::from(last.place.is_some());
            }
            // The default profile's code has a place for each instruction.
            assert_eq!(certain > 0, profile == Profile::Default, "{profile} {name}");
        }

        // Only the loop can have run after the write. But the second run did not see it end either.
        let hash = send(&on.node, Some(&on.at), &call("stuck()", &[]), json!({ "gas": "0xea60" }));
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        let (places, certain) = ends(report.failure.as_ref().unwrap());
        let one = places.len() == 1 && places.iter().all(|p| p.contains("while true { }"));
        assert!(one && certain == (profile == Profile::Default), "{profile}\n{}", report.text());
        assert!(certain || report.text().contains("not certain: probably this place"), "{}", report.text());
    }
}

/// A creation that returns its code and cannot pay for storing it has failed.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_creation_whose_code_was_not_stored_failed() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    for profile in Profile::ALL {
        let on = Lab::merged(&project, profile);
        let status = |hash: &str| {
            rpc_result(on.node.url(), "eth_getTransactionReceipt", json!([hash])).unwrap()["status"].clone()
        };
        let stored = |frame: &str, report: &Report| {
            let kid = report.frames.iter().find(|f| f.contract.as_deref() == Some(frame));
            kid.map(|f| f.outcome)
        };
        let code = format!("0x{}{}", hex::encode(project.creation(profile)), word(1));
        let from = rpc_result(on.node.url(), "eth_accounts", json!([])).unwrap()[0].clone();
        let needs = rpc_result(on.node.url(), "eth_estimateGas", json!([{ "from": from, "data": code }])).unwrap();
        let needs = u64::from_str_radix(needs.as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
        let hash = send(&on.node, None, &code, json!({ "gas": format!("{:#x}", needs - 3000) }));
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        assert_eq!(status(&hash), "0x0");
        let (cause, places, ..) = told(&report);
        assert_eq!((cause.as_str(), places), ("code_not_stored", vec!["merged unknown".to_owned()]));
        assert_eq!((stored("merged", &report), stored("Kid", &report)), (Some("code_not_stored"), Some("returned")));

        // The same in a contract that it creates.
        let short = (60_000..140_000).step_by(1000).find_map(|gas| {
            let data = call("makes(uint256)", &numbers(&[1]));
            let hash = send(&on.node, Some(&on.at), &data, json!({ "gas": format!("{gas:#x}") }));
            let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
            (stored("Kid", &report) == Some("code_not_stored")).then_some(report)
        });
        let report = short.expect("one of these pays for the kid's constructor and not for its code");
        let (cause, places, ..) = told(&report);
        let made = merged("merged", "fn makes(", "new Kid()");
        assert_eq!((cause.as_str(), places), ("code_not_stored", vec![made, "Kid unknown".to_owned()]));
    }
}

/// A creation that holds another contract's code, and contracts that live only in the transaction that failed.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn created_contracts_are_known_by_their_creation() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    for profile in Profile::ALL {
        let on = Lab::merged(&project, profile);
        let refused = merged("merged", "constructor(", "require(n != 0, Numbered(n));");
        let code = format!("0x{}{}", hex::encode(project.creation(profile)), word(0));
        let hash = send(&on.node, None, &code, json!({}));
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        assert_eq!(told(&report).1, [refused], "{}", report.text());
        assert_eq!(report.frames[1].contract.as_deref(), Some("Kid"));

        let stack = [
            merged("merged", "fn makes(", "k.half(n)"),
            format!("Kid {}", place("kid.barchan", include_str!("debug/kid.barchan"), "fn half(", "50 - n")),
        ];
        on.fails("makes(uint256)", &numbers(&[51]), "arithmetic", &stack, &["left 50", "right 51"], PANIC_11);
        let report = on.run("makes(uint256)", &numbers(&[51]), json!({}));
        assert!(report.frames[1..].iter().all(|f| f.contract.as_deref() == Some("Kid")), "{}", report.text());

        // Code that is changed later does not make the old transaction another build's.
        let hash = send(&on.node, Some(&on.at), &call("burn2(uint256)", &numbers(&[3])), json!({}));
        // The new code belongs to the block after the next.
        rpc_result(on.node.url(), "evm_mine", json!([])).unwrap();
        rpc_result(on.node.url(), "anvil_setCode", json!([on.at, "0x00"])).unwrap();
        rpc_result(on.node.url(), "evm_mine", json!([])).unwrap();
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        assert_eq!(told(&report).1, [merged("merged", "fn burn2(", "balances[caller] -= n;")]);
    }
}

/// The place of `expression` on the line of `debug/fixed.barchan` that holds `line`.
fn fixed(contract: &str, line: &str, expression: &str) -> String {
    format!("{contract} {}", place("contract.barchan", include_str!("debug/fixed.barchan"), line, expression))
}

/// Deployed code holds its immutables where the published code has zeros. It is still that build's, and what a check
/// read from them is known.
#[test]
#[ignore = "needs BARCHAN_SOLC, BARCHAN_ANVIL and BARCHAN_FORGE"]
fn code_with_immutables_is_known_and_so_are_their_values() {
    const TEST: &str = "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
interface Vm {
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
}
contract CallersTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address fixed_;
    // The last word is the constructor's argument.
    function made(uint256 cap) internal returns (address a) {
        bytes memory code = hex\"CODE\";
        assembly {
            mstore(add(code, mload(code)), cap)
            a := create(0, add(code, 32), mload(code))
        }
    }
    function setUp() public { fixed_ = made(1); }
    function test_replaced() public {
        uint256 before = vm.snapshotState();
        address first = made(8);
        (bool ok, ) = first.staticcall(abi.encodeWithSignature(\"left(uint256)\", 1));
        vm.revertToState(before);
        require(ok && made(5) == first, \"another address\");
        (ok, ) = first.staticcall(abi.encodeWithSignature(\"left(uint256)\", 9));
        require(ok, \"left\");
    }
    function test_left() public view {
        (bool ok, ) = fixed_.staticcall(abi.encodeWithSignature(\"left(uint256)\", 2));
        require(ok, \"left\");
    }
}
";
    let tmp = tempfile::tempdir().unwrap();
    let (text, floor) = (include_str!("debug/fixed.barchan"), include_str!("debug/floor.barchan"));
    let project = Project::new(tmp.path(), "fixed", &[("contract.barchan", text), ("floor.barchan", floor)]);
    for profile in Profile::ALL {
        let on = Lab::made(&project, profile, 5);
        let left = || fixed("fixed", "fn left(", "cap - n");
        let take = fixed("fixed", "require(n <= cap);", "require(n <= cap);");
        on.fails("take(uint256)", &numbers(&[6]), "require", &[take], &["left 6", "right 5"], EMPTY);
        on.fails("left(uint256)", &numbers(&[6]), "arithmetic", &[left()], &["left 5", "right 6"], PANIC_11);
        let report = on.run("left(uint256)", &numbers(&[6]), json!({}));
        assert_eq!(report.frames[0].identified_by, "whole_code");

        // A created contract has immutables of its own.
        let at = [
            fixed("fixed", "kid.above(n)", "kid.above(n)"),
            format!("Floor {}", place("floor.barchan", floor, "n - floor", "n - floor")),
        ];
        on.fails("below(uint256)", &numbers(&[3]), "arithmetic", &at, &["left 3", "right 6"], PANIC_11);

        // The statement that passes a reply on, then the failure that the reply is of.
        let inner = call("left(uint256)", &numbers(&[9]));
        let data = format!("{:0<128}", inner.trim_start_matches("0x"));
        let words = [word(32), word(36), data];
        let at = [fixed("fixed", "revert(reply)", "revert(reply);"), left()];
        on.fails("relay(bytes)", &words, "arithmetic", &at, &["left 5", "right 9"], PANIC_11);

        let code = format!("0x{}{}", hex::encode(project.creation(profile)), word(7));
        let hash = send(&on.node, None, &code, json!({}));
        let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
        assert_eq!(told(&report).1, [fixed("fixed", "require(n != 7);", "require(n != 7);")]);

        // Forge's dump of a test does not hold the code, whose constructor took 1 here. Then one address has two
        // deployments, first with 8 and then with 5.
        let forge = Foundry::new(tmp.path(), &project, profile, TEST);
        for (name, known) in [("test_left", ["left 1", "right 2"]), ("test_replaced", ["left 5", "right 9"])] {
            let report = explain(&forge.dump(name, "FAIL"), &[project.artifact(profile)]);
            let found: Vec<_> =
                report.caught.iter().chain(&report.failure).map(|f| (stack(&report, f), values(f))).collect();
            let is_known = |(at, values): &(Vec<String>, Vec<String>)| at.last() == Some(&left()) && *values == known;
            assert!(found.iter().any(is_known), "{profile} {name} {found:?}\n{}", report.text());
        }
    }
}

/// Where a call runs out of gas, in code that another function shares.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_halt_is_placed_in_the_function_that_ran() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    for profile in Profile::ALL {
        let on = Lab::merged(&project, profile);
        // `total` is slot 1.
        on.node.set_storage_at(&on.at, 1, [1; 32]).unwrap();
        let mut stored = 0;
        for name in ["withdraw2", "burn2"] {
            let line = format!("fn {name}(");
            let text = include_str!("debug/merged.barchan");
            let number = 1 + text.lines().position(|l| l.contains(&line)).unwrap();
            for gas in (21_500..32_000).step_by(250) {
                let data = call(&format!("{name}(uint256)"), &numbers(&[0]));
                let hash = send(&on.node, Some(&on.at), &data, json!({ "gas": format!("{gas:#x}") }));
                let report = explain(&input(&on.node, &hash), std::slice::from_ref(&on.artifact));
                let Some(failure) = &report.failure else { continue };
                assert_eq!(failure.cause, "halt");
                let last = failure.stack.last().unwrap();
                let places: Vec<&Place> = last.candidates.iter().chain(&last.place).collect();
                let here = |p: &&Place| p.path.is_none() || p.line == number;
                assert!(!places.is_empty() && places.iter().all(here), "{profile} {name} {gas}\n{}", report.text());
                // A write tells by its slot and value which statement it is.
                if failure.summary.contains("SSTORE") {
                    stored += 1;
                    assert!(last.place.is_some(), "{profile} {name} {gas}\n{}", report.text());
                }
            }
        }
        assert!(stored > 0, "no gas limit stopped at a write");
    }
}

/// A published crate with a `CONTRACT`, from its committed export, whose build records its sources as `build` does.
fn crate_build(root: &Path, name: &str, fixture: &str, profile: Profile, recorded: bool) -> (PathBuf, PathBuf) {
    let project = root.join("crates").join(name);
    fs::create_dir_all(project.join("src")).unwrap();
    let text = common::text(fixture);
    let export = export::parse(&text).unwrap();
    let mut inputs = vec![];
    for file in ["src/lib.rt", "CONTRACT"].into_iter().filter(|f| common::example_dir(name).join(f).is_file()) {
        fs::copy(common::example_dir(name).join(file), project.join(file)).unwrap();
        let sha256 = sha256_hex(&fs::read(project.join(file)).unwrap());
        inputs.push((format!("{}/{file}", export.package()), sha256));
    }
    let options = Options {
        export: &export,
        export_bytes: text.as_bytes(),
        out_root: &root.join(if recorded { "built" } else { "translated" }).join(profile.name()),
        solc: &common::tools().0,
        profile,
        proof: json!({ "status": "unchecked" }),
        inputs: if recorded { inputs } else { vec![] },
    };
    let wrapper = Wrapper::load(&project).unwrap();
    (project, artifacts::build(&options, wrapper.as_ref()).unwrap().dir)
}

/// `CONTRACT` statements and the Rattle expressions behind them.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_contract_file_and_its_rattle_functions_are_placed() {
    let tmp = tempfile::tempdir().unwrap();
    let node = start();
    let accounts = rpc_result(node.url(), "eth_accounts", json!([])).unwrap();
    let me = address(accounts[0].as_str().unwrap());
    let solc = common::tools().0;
    let code = |dir: &Path| {
        hex::decode(fs::read_to_string(dir.join("creation.hex")).unwrap().trim().trim_start_matches("0x")).unwrap()
    };
    for p in Profile::ALL {
        let run = |(project, dir): &(PathBuf, PathBuf), hash: &str| {
            debug::run(&input(&node, hash), std::slice::from_ref(dir), std::slice::from_ref(project), &solc).unwrap()
        };
        let at = |name: &str, file: &str, line: &str, expression: &str| {
            format!("{name} {}", place(file, &common::example(name, file), line, expression))
        };
        let token = crate_build(tmp.path(), "managed_token", "managed/real-managed_token", p, true);
        // The holder has 2¹²⁸, whose low limb is zero.
        let high = format!("{:0>32}{:032x}", 1, 0);
        let arguments = hex::decode([me.clone(), me.clone(), high].concat()).unwrap();
        let account = deploy(&node, &[code(&token.1), arguments].concat());
        let mint = |words: &[String]| {
            run(&token, &send(&node, Some(&account), &call("mint(address,uint256)", words), json!({})))
        };
        let (cause, lines, ..) = told(&mint(&numbers(&[5, 1])));
        assert_eq!(
            (cause.as_str(), lines),
            ("require", vec![at("managed_token", "CONTRACT", "require allowed", "require allowed == true")])
        );

        // The supply's high limb is 1, and adding 2¹²⁸ − 1 to it leaves no room. `sh + ah` comes first of four such sums.
        send(&node, Some(&account), &call("grantMinter(address)", std::slice::from_ref(&me)), json!({}));
        let report = mint(&[word(5), format!("{:f<32}{:032x}", "", 0)]);
        let (cause, lines, ..) = told(&report);
        assert_eq!(cause, "arithmetic");
        let sums = "let nsh = if sc { sh + ah + 1 } else { sh + ah };";
        let text = common::example("managed_token", "src/lib.rt");
        let truth = place("src/lib.rt", &text, "else { sh + ah };", "sh + ah");
        assert!(text.contains(sums));
        assert_eq!(*lines.last().unwrap(), format!("managed_token {truth}"), "{p}");

        // A constructor's `require`, in a transaction whose receipt has no address.
        let bad = [word(0), me.clone(), word(1)].concat();
        let hash = send(&node, None, &format!("0x{}{bad}", hex::encode(code(&token.1))), json!({}));
        let report = run(&token, &hash);
        assert_eq!(
            told(&report).1,
            [at("managed_token", "CONTRACT", "require initial_owner", "require initial_owner != 0")],
            "{p}"
        );
        assert_eq!(report.frames[0].function.as_deref(), Some("constructor"));

        // 65535 is outside `quote`'s precondition: 65525 · 3 does not fit a `u16`.
        let quote = crate_build(tmp.path(), "quote", "arithmetic/real-quote", p, true);
        let account = deploy(&node, &code(&quote.1));
        let hash = send(&node, Some(&account), &call("quote(uint16)", &numbers(&[65535])), json!({}));
        let (cause, lines, ..) = told(&run(&quote, &hash));
        let want = at("quote", "src/lib.rt", "else { (x - 10) * 3 }", "(x - 10) * 3");
        assert_eq!((cause.as_str(), lines.last().unwrap()), ("arithmetic", &want));
        // The same bytecode from a build that records no source at all: a line of its Yul, called that.
        let bare = crate_build(tmp.path(), "quote", "arithmetic/real-quote", p, false);
        let report = run(&bare, &hash);
        let last = report.failure.as_ref().unwrap().stack.last().unwrap();
        let places: Vec<&Place> = last.candidates.iter().chain(&last.place).collect();
        assert!(!places.is_empty() && places.iter().all(|p| p.precision == "yul"), "{}", report.text());
        assert!(report.warnings.iter().any(|w| w.contains("records no Rattle sources")), "{:?}", report.warnings);
        assert_eq!(report.artifacts[0].project, None, "nothing was compared");

        let div = crate_build(tmp.path(), "word_div", "word_div/real-word_div", p, true);
        let account = deploy(&node, &code(&div.1));
        let hash = send(&node, Some(&account), &call("divmod(uint256,uint256)", &numbers(&[1, 0])), json!({}));
        let (cause, lines, ..) = told(&run(&div, &hash));
        assert_eq!(
            (cause.as_str(), lines),
            ("divisor", vec![at("word_div", "CONTRACT", "let (q, r)", "let (q, r) = divmod(a, b)")])
        );
    }
}

/// The pool calls `transferFrom` in several places, so they share one helper. What fails in it is told by its kind, at
/// the statement that made the call, and a failure of the token leads into the token.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_call_through_a_shared_helper_is_placed_at_its_statement() {
    let tmp = tempfile::tempdir().unwrap();
    let node = start();
    let accounts = rpc_result(node.url(), "eth_accounts", json!([])).unwrap();
    let me = address(accounts[0].as_str().unwrap());
    let solc = common::tools().0;
    for p in Profile::ALL {
        let (pool, token) = (
            crate_build(tmp.path(), "pool", "pool/real-pool", p, true),
            crate_build(tmp.path(), "token", "token/real-token", p, true),
        );
        let made = |(_, dir): &(PathBuf, PathBuf), arguments: &[String]| {
            let code = fs::read_to_string(dir.join("creation.hex")).unwrap();
            let code = format!("{}{}", code.trim().trim_start_matches("0x"), arguments.concat());
            deploy(&node, &hex::decode(code).unwrap())
        };
        let explained = |hash: &str| {
            let (dirs, projects) = ([pool.1.clone(), token.1.clone()], [pool.0.clone(), token.0.clone()]);
            debug::run(&input(&node, hash), &dirs, &projects, &solc).unwrap()
        };
        let seed = |pool: &str, fields: Value| {
            explained(&send(&node, Some(pool), &call("seed(uint256,uint256)", &numbers(&[1000, 4000])), fields))
        };
        let pulls = |name: &str| {
            let line = format!("let pulled_{name} = t{name}.transferFrom(caller, this, amount");
            let expression =
                format!("let pulled_{name} = t{name}.transferFrom(caller, this, amount{})", name.to_uppercase());
            format!("pool {}", place("CONTRACT", &common::example("pool", "CONTRACT"), &line, &expression))
        };
        let [x, y] = [(); 2].map(|()| made(&token, &[me.clone(), word(1_000_000)]));

        // No allowance: the token's own check fails, in the function that the pool called.
        let at = made(&pool, &[address(&x), address(&y)]);
        let report = seed(&at, json!({}));
        let (cause, lines, ..) = told(&report);
        assert_eq!((cause.as_str(), &lines[0]), ("arithmetic", &pulls("x")), "{p}\n{}", report.text());
        assert!(lines[1].starts_with("token CONTRACT:") && report.caught.is_empty(), "{p}\n{}", report.text());

        let short = deploy(&node, &hex::decode(SHORT).unwrap());
        for (token, cause) in [(address(&short), "external_result"), (word(0xdead), "external_code")] {
            let report = seed(&made(&pool, &[token, address(&y)]), json!({}));
            let (found, lines, ..) = told(&report);
            assert_eq!((found.as_str(), lines), (cause, vec![pulls("x")]), "{p}\n{}", report.text());
        }

        // Wherever the gas ends, some place is named. Near 155,000 the optimized pool stops inside the helper, after its call.
        for token in [&x, &y] {
            send(&node, Some(token), &call("approve(address,uint256)", &[address(&at), word(1_000_000)]), json!({}));
        }
        let mut in_the_pool = 0;
        for gas in (100_000..200_000).step_by(12_000).chain((154_500..156_500).step_by(250)) {
            let snapshot = rpc_result(node.url(), "evm_snapshot", json!([])).unwrap();
            let report = seed(&at, json!({ "gas": format!("{gas:#x}") }));
            rpc_result(node.url(), "evm_revert", json!([snapshot])).unwrap();
            let Some(failure) = &report.failure else { continue };
            let last = failure.stack.last().unwrap();
            let places = last.candidates.iter().chain(&last.place).count();
            in_the_pool += usize::from(last.frame == 0);
            assert!(places > 0 && failure.cause != "unknown", "{p} {gas}\n{}", report.text());
        }
        assert!(in_the_pool > 2, "{in_the_pool} runs ended in the pool");
    }
}

/// A program's item: the call in the `.barchan` file, then the expression in the crate's `.rt` file.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn an_item_of_a_program_is_placed_in_its_rattle_source() {
    let mut ws = Workspace::new();
    ws.solc = common::tools().0;
    let node = start();
    let accounts = rpc_result(node.url(), "eth_accounts", json!([])).unwrap();
    let me = address(accounts[0].as_str().unwrap());
    let ledger = common::example("batch_lib", "ledger.barchan");
    let rattle = common::example("batch_lib", "src/lib.rt");
    for p in Profile::ALL {
        let dir = publish_batch_with(&ws, p, |mir| mir).unwrap();
        let code = fs::read_to_string(dir.join("creation.hex")).unwrap();
        let code = [
            hex::decode(code.trim().trim_start_matches("0x")).unwrap(),
            hex::decode([me.clone(), word(5)].concat()).unwrap(),
        ];
        let account = deploy(&node, &code.concat());
        // The owner pays 6 to itself and has 5.
        let mut words = vec![word(0), word(1), me.clone(), word(6)];
        words.extend(numbers(&[1, 0, 1, 0, 1, 0]));
        let pay = "pay(uint8,uint256,address,uint256,address,uint256,address,uint256,address,uint256)";
        let hash = send(&node, Some(&account), &call(pay, &words), json!({}));
        let source = ws.path("rattle/examples/batch");
        let report = debug::run(&input(&node, &hash), &[dir], &[source], &ws.solc).unwrap();
        let in_ledger =
            |line: &str, e: &str| format!("batch {}", place("../batch_lib/ledger.barchan", &ledger, line, e));
        let (cause, lines, values, data) = told(&report);
        assert_eq!(cause, "arithmetic", "{}", report.text());
        let nh = place("../batch_lib/src/lib.rt", &rattle, "let nh = if borrow { xh", "xh - ah - 1");
        let last = format!("batch {nh}");
        let want = [
            in_ledger("let tally = run", "run(mode, batch, count)"),
            in_ledger("settle(caller, payment);", "settle(caller, payment)"),
            in_ledger("spend(balances[from], amount);", "spend(balances[from], amount)"),
            last,
        ];
        assert_eq!(lines, want, "{p} {}", report.text());
        assert_eq!(data.as_deref(), EMPTY);
        assert_eq!(values, ["left 0", "right 1"], "{p}");
    }
}

/// The acceptance path of the RFC: Foundry's own dump of a failing test, in both profiles.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_FORGE"]
fn a_failing_foundry_test_is_traced_to_the_callee_expression() {
    let tmp = tempfile::tempdir().unwrap();
    let (vault, router) = (Project::nested(tmp.path(), "vault"), Project::nested(tmp.path(), "router"));
    let example = repo("examples/foundry-nested-debug");
    fs::create_dir(tmp.path().join("test")).unwrap();
    for file in ["foundry.toml", "test/NestedDebug.t.sol"] {
        fs::copy(example.join(file), tmp.path().join(file)).unwrap();
    }
    let forge = std::env::var("BARCHAN_FORGE").expect("BARCHAN_FORGE");
    let solidity = fs::read_to_string(tmp.path().join("test/NestedDebug.t.sol")).unwrap();
    let test = |line: &str| format!("NestedDebugTest {}", place("test/NestedDebug.t.sol", &solidity, line, line));
    let desk = format!(
        "Desk {}",
        place(
            "test/NestedDebug.t.sol",
            &solidity,
            "vault.withdraw(amount, doubled)",
            "vault.withdraw(amount, doubled)"
        )
    );
    let solc = common::tools().0;
    // By hand, from the sources.
    let barchan = ["vault contract.barchan:9:20 Fees.net(amount, fee)", "vault fees.barchan:6:16 amount - fee"]
        .map(str::to_owned);
    let asks = "router contract.barchan:12:20 vault.withdraw(amount, fee)".to_owned();
    for p in Profile::ALL {
        let (v, r) = (vault.artifact(p), router.artifact(p));
        let dump = |name: &str| {
            let file = tmp.path().join(format!("{p}-{name}.json"));
            let out = Command::new(&forge)
                .args(["test", "--offline", "--use", solc.to_str().unwrap(), "--match-test", name])
                .args(["--debug", "--dump", file.to_str().unwrap()])
                .current_dir(tmp.path())
                .env("VAULT_ARTIFACT", &v)
                .env("ROUTER_ARTIFACT", &r)
                .output()
                .unwrap();
            assert!(String::from_utf8_lossy(&out.stdout).contains("1 failed"), "{out:?}");
            file
        };
        let both = [v.clone(), r.clone()];
        let explained = |file: &Path| debug::run(&Input::ForgeDump(file.to_owned()), &both, &[], &solc).unwrap();

        let report = explained(&dump("test_throughSolidity"));
        let want = [vec![test("desk.settle(vault, 7, 4)"), desk.clone()], barchan.to_vec()].concat();
        let below = vec!["left 7".to_owned(), "right 8".to_owned()];
        assert_eq!(told(&report), ("arithmetic".to_owned(), want, below.clone(), PANIC_11.map(str::to_owned)), "{p}");
        assert_eq!(report.frames.last().unwrap().identified_by, "executed_instructions");
        assert_eq!(report.warnings.len(), 1, "the router did not run: {:?}", report.warnings);

        let through = dump("test_throughBarchan");
        let report = explained(&through);
        let want = [vec![test("router.collect(address(vault), 7, 5, 3)"), asks.clone()], barchan.to_vec()].concat();
        assert_eq!(told(&report), ("arithmetic".to_owned(), want, below, PANIC_11.map(str::to_owned)), "{p}");
        assert!(report.caught.is_empty() && report.warnings.is_empty());
        assert!(report.artifacts.iter().all(|a| a.profile == p.name()));

        // The assertion failed, and the reason is the call that the test caught.
        let report = explained(&dump("test_caught"));
        let (cause, lines, _, data) = told(&report);
        assert_eq!((cause.as_str(), lines), ("solidity_revert", vec![test("require(ok, \"withdraw failed\")")]), "{p}");
        assert_eq!(data.as_deref(), Some("Error(\"withdraw failed\")"));
        assert_eq!(stack(&report, &report.caught[0]), barchan, "{p}");

        // The command says the same, and leaves it in each project.
        let paths: Vec<&str> = [&through, &v, &r].iter().map(|p| p.to_str().unwrap()).collect();
        let (code, out) = cli(&["debug", "--forge-dump", paths[0], "--artifact", paths[1], "--artifact", paths[2]]);
        assert_eq!(
            (code, &out["command"], &out["result"]["schema"]),
            (0, &json!("debug"), &json!("barchan.debug-trace/1"))
        );
        assert_eq!(out["result"]["failure"]["stack"].as_array().unwrap().last().unwrap()["place"]["line"], 6);
        for project in [&vault, &router] {
            let left: Value = serde_json::from_str(&project.source(TRACE_FILE)).unwrap();
            assert_eq!(left, out["result"]);
        }

        // The other profile's build of the same source is not what ran.
        let other = Profile::ALL.into_iter().find(|o| *o != p).unwrap();
        let wrong = vault.artifact(other);
        let (code, out) =
            cli(&["debug", "--forge-dump", paths[0], "--artifact", wrong.to_str().unwrap(), "--artifact", paths[2]]);
        assert_eq!((code, &out["diagnostic"]["category"]), (11, &json!("stale_source_map")), "{out}");
        let message = out["diagnostic"]["message"].as_str().unwrap();
        assert!(message.contains("is not that of any artifact") && message.contains("at pc "), "{message}");
    }
}

/// Solidity callers that catch a failure and then fail on their own, and a dump of calls that end in every way.
const CALLERS: &str = r#"
pragma solidity ^0.8.20;
interface IPeer { function bad(uint256) external; function flag(bool) external; }
error Bad(uint256 n);
contract Again {
    function run(uint256 n, uint256 g) external returns (uint256) {
        if (n == 0) return 0;
        (bool ok,) = address(this).call{gas: g}(abi.encodeCall(this.run, (n - 1, g)));
        return ok ? 1 : 2;
    }
}
contract CallersTest {
    function peer() internal returns (IPeer p) {
        bytes memory code = hex"CODE";
        assembly { p := create(0, add(code, 32), mload(code)) }
        require(address(p) != address(0), "no peer");
    }
    function test_own() external { IPeer p = peer(); try p.bad(3) { } catch { } revert Bad(3); }
    function test_copy() external { IPeer p = peer(); try p.bad(3) { } catch (bytes memory) { revert Bad(3); } }
    function test_empty() external { IPeer p = peer(); try p.flag(true) { } catch { } revert(); }
    function test_passes() external { IPeer p = peer(); p.bad(3); }
    function test_raises() external {
        (bool ok, bytes memory reply) = address(peer()).call(abi.encodeCall(IPeer.bad, 3));
        if (!ok) { assembly { revert(add(reply, 32), mload(reply)) } }
    }
    function test_starves() external {
        Again a = new Again();
        for (uint256 g = 400; g < 1600; g += 3) a.run(3, g);
        revert();
    }
}
"#;

/// A Foundry project with one test file, whose `CODE` is `debug/merged.barchan`'s after its constructor took 1.
struct Foundry {
    dir: PathBuf,
    text: String,
}

impl Foundry {
    fn new(root: &Path, project: &Project, profile: Profile, test: &str) -> Foundry {
        let dir = root.join(format!("forge-{profile}"));
        fs::create_dir_all(dir.join("test")).unwrap();
        fs::write(dir.join("foundry.toml"), "[profile.default]\nsrc = \"src\"\ntest = \"test\"\n").unwrap();
        let code = hex::encode([project.creation(profile), hex::decode(word(1)).unwrap()].concat());
        let text = test.replace("CODE", &code);
        fs::write(dir.join("test/Callers.t.sol"), &text).unwrap();
        Foundry { dir, text }
    }

    /// The dump of the test `name`, which ends with `result`.
    fn dump(&self, name: &str, result: &str) -> Input {
        let forge = std::env::var("BARCHAN_FORGE").expect("BARCHAN_FORGE");
        let file = self.dir.join(format!("{name}.json"));
        let out = Command::new(&forge)
            .args(["test", "--offline", "--use", common::tools().0.to_str().unwrap(), "--match-test"])
            .args([&format!("^{name}\\("), "--debug", "--dump", file.to_str().unwrap()])
            .current_dir(&self.dir)
            .output()
            .unwrap();
        assert!(String::from_utf8_lossy(&out.stdout).contains(result), "{name}: {out:?}");
        Input::ForgeDump(file)
    }

    fn at(&self, line: &str, expression: &str) -> String {
        format!("CallersTest {}", place("test/Callers.t.sol", &self.text, line, expression))
    }
}

#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_FORGE"]
fn a_solidity_caller_is_blamed_for_its_own_failure_only() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    for p in Profile::ALL {
        let foundry = Foundry::new(tmp.path(), &project, p, CALLERS);
        let run = |name: &str, artifacts: &[PathBuf]| explain(&foundry.dump(name, "1 failed"), artifacts);
        let artifact = [project.artifact(p)];
        let at = |line: &str, e: &str| foundry.at(line, e);
        let bad = merged("merged", "fn bad(n: uint256) external pure", "revert Bad(n);");
        let empty = merged("merged", "fn flag(", "revert();");
        // solc marks the error where the program ends, and Foundry shows that range.
        for (name, own, theirs) in
            [("test_own", "Bad(3)", &bad), ("test_copy", "Bad(3)", &bad), ("test_empty", "revert()", &empty)]
        {
            let report = run(name, &artifact);
            let (cause, lines, ..) = told(&report);
            assert_eq!((cause.as_str(), lines), ("solidity_revert", vec![at(name, own)]), "{p}\n{}", report.text());
            assert_eq!(caught(&report), [vec![theirs.clone()]], "{p}");
        }
        for name in ["test_passes", "test_raises"] {
            let report = run(name, &artifact);
            assert_eq!((told(&report).1.last(), report.caught.len()), (Some(&bad), 0), "{p}\n{}", report.text());
        }

        // Each outer call had all the gas it wanted, so each returned, however its own calls ended.
        let report = run("test_starves", &artifact);
        let outer: Vec<&str> =
            report.frames.iter().filter(|f| f.parent == Some(0) && f.kind == "call").map(|f| f.outcome).collect();
        assert_eq!((outer.len(), outer.iter().filter(|o| **o == "returned").count()), (400, 400), "{p}");
        assert!(report.frames.iter().any(|f| f.outcome == "halted"));
    }
}

/// Tests that have Foundry change what a call gives. The last line of each that calls `p.bad(3)` fails.
const CHEATS: &str = r#"
pragma solidity ^0.8.20;
interface Vm {
    function expectRevert() external;
    function expectRevert(bytes4) external;
    function expectRevert(bytes calldata) external;
    function expectRevert(address) external;
    function expectRevert(uint64) external;
    function expectPartialRevert(bytes4) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function mockCallRevert(address, bytes calldata, bytes calldata) external;
    function assumeNoRevert() external;
    function prank(address) external;
    function expectCall(address, bytes calldata) external;
    function deployCode(string calldata) external returns (address);
}
interface IPeer {
    function bad(uint256) external;
    function boom() external returns (uint256);
    function flag(bool) external;
    function passes(uint256, uint256) external;
    function on(address) external;
    function shut() external;
    function again(address) external;
    function pause() external;
    function makes(uint256) external returns (uint256);
}
error Bad(uint256 n);
error Closed();
contract Picky { constructor(uint256 n) { require(n != 1, "picky"); } }
contract Nested {
    function go(Vm vm, IPeer p) external { vm.expectRevert(); p.flag(true); }
}
contract Relay {
    function go(IPeer p) external { p.flag(true); }
    function goes(IPeer p) external { try p.flag(true) { } catch { revert("its own"); } }
}
contract Plain { uint256 public n = 1; }
contract CallersTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    IPeer p;
    IPeer q;
    function peer() internal returns (IPeer made) {
        bytes memory code = hex"CODE";
        assembly { made := create(0, add(code, 32), mload(code)) }
        require(address(made) != address(0), "no peer");
    }
    function setUp() external { p = peer(); q = peer(); }

    function test_any() external { vm.expectRevert(); p.flag(true); p.bad(3); }
    function test_selector() external { vm.expectRevert(Closed.selector); p.shut(); p.bad(3); }
    function test_data() external { vm.expectRevert(abi.encodeWithSelector(Bad.selector, 4)); p.bad(4); p.bad(3); }
    function test_partial() external { vm.expectPartialRevert(Bad.selector); p.bad(4); p.bad(3); }
    function test_count() external { vm.expectRevert(uint64(2)); p.bad(4); p.flag(true); p.bad(3); }
    function test_reverter() external { vm.expectRevert(address(q)); p.on(address(q)); p.bad(3); }
    function test_nested() external { new Nested().go(vm, p); p.bad(3); }
    function test_result() external { vm.expectPartialRevert(Bad.selector); p.boom(); p.bad(3); }
    function test_creates() external { vm.expectRevert(); new Picky(1); p.bad(3); }
    function test_low() external {
        vm.expectRevert(); (bool ok,) = address(p).call(abi.encodeCall(IPeer.flag, (true))); require(ok, "changed");
        p.bad(3);
    }
    function test_caught() external { vm.expectRevert(); p.again(address(q)); p.bad(3); }

    function test_relayed() external { Relay r = new Relay(); vm.expectRevert(); r.go(p); p.bad(3); }
    function test_relay_catches() external { Relay r = new Relay(); vm.expectRevert(); r.goes(p); p.bad(3); }
    function test_deploys() external {
        require(Plain(vm.deployCode("Callers.t.sol:Plain")).n() == 1); p.bad(3);
    }

    function test_unmet() external { vm.expectRevert(Bad.selector); p.pause(); }
    function test_other() external { vm.expectRevert(Bad.selector); p.flag(true); }
    function test_assumed() external { vm.assumeNoRevert(); p.flag(true); }
    function test_nobody() external { p.on(address(0x1234)); }
    function test_call() external { vm.expectCall(address(p), abi.encodeCall(IPeer.bad, (5))); p.pause(); }

    function test_pauses() external { q.pause(); revert(); }
    function test_stale() external { q.pause(); p.boom(); }

    function test_mocked() external { vm.mockCall(address(p), abi.encodeCall(IPeer.pause, ()), ""); p.pause(); p.bad(3); }
    function test_mock_reverts() external { vm.mockCallRevert(address(p), abi.encodeCall(IPeer.pause, ()), "no"); p.pause(); }
    function test_pranked() external { vm.prank(address(9)); p.bad(3); }
}
"#;

/// Foundry gives a caller something else than its call gave after some cheatcodes.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_FORGE"]
fn a_result_that_foundry_replaced_is_told_from_the_calls_own() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    let bad = merged("merged", "fn bad(n: uint256) external pure", "revert Bad(n);");
    let flag = merged("merged", "fn flag(", "revert();");
    let boom = merged("merged", "fn boom() external pure", "revert Bad(9);");
    let shut = merged("merged", "fn shut() external pure", "revert Closed();");
    let on = merged("merged", "fn on(", "revert(data);");
    let nobody = merged("merged", "fn on(", "try p.bad(3) { } catch (data) { revert(data); }");
    let again = merged("merged", "fn again(", "revert Bad(3);");
    for p in Profile::ALL {
        let foundry = Foundry::new(tmp.path(), &project, p, CHEATS);
        let artifact = [project.artifact(p)];
        let run = |name: &str, result: &str| explain(&foundry.dump(name, result), &artifact);
        let handled = |report: &Report| -> Vec<(&str, Vec<String>)> {
            report.caught.iter().map(|f| (f.handled.unwrap(), stack(report, f))).collect()
        };

        // An expected revert is no failure of the test. The one after it is.
        let expected = |at: &[&String]| ("expected_revert", at.iter().map(|a| (*a).clone()).collect::<Vec<_>>());
        for (name, before) in [
            ("test_any", vec![expected(&[&flag])]),
            ("test_selector", vec![expected(&[&shut])]),
            ("test_data", vec![expected(&[&bad])]),
            ("test_partial", vec![expected(&[&bad])]),
            ("test_count", vec![expected(&[&bad]), expected(&[&flag])]),
            ("test_reverter", vec![expected(&[&on, &bad])]),
            ("test_nested", vec![expected(&[&flag])]),
            ("test_result", vec![expected(&[&boom])]),
            ("test_creates", vec![]),
            ("test_low", vec![expected(&[&flag])]),
            ("test_caught", vec![expected(&[&again]), ("caught", vec![bad.clone()])]),
            // The test expected the relay's failure, which is the peer's only if the relay passed it on.
            ("test_relayed", vec![expected(&[&flag])]),
            ("test_relay_catches", vec![("caught", vec![flag.clone()])]),
        ] {
            let report = run(name, "1 failed");
            assert_eq!(told(&report).1.last(), Some(&bad), "{p} {name}\n{}", report.text());
            assert_eq!(report.failure.as_ref().unwrap().handled, None);
            assert_eq!(handled(&report), before, "{p} {name}\n{}", report.text());
            assert!(report.frames.iter().any(|f| f.replaced == Some("expected_revert")));
            assert!(
                before.iter().all(|(handled, _)| *handled == "caught")
                    || report.text().contains("the test expected this failure (vm.expectRevert):")
            );
        }

        // The cheatcode creates the contract, not an instruction of the test's.
        let report = run("test_deploys", "1 failed");
        assert_eq!(told(&report).1.last(), Some(&bad), "{p}\n{}", report.text());
        assert_eq!(handled(&report), vec![]);

        // The error that ended these is Foundry's, and nothing was caught. The other two callees failed too.
        for (name, line, note, callee) in [
            ("test_unmet", "p.pause()", "next call did not revert as expected", None),
            ("test_other", "p.flag(true)", "reverted as expected, but without data", Some(&flag)),
            ("test_nobody", "p.on(address(0x1234))", "non-contract address", Some(&nobody)),
        ] {
            let report = run(name, "1 failed");
            let places = [foundry.at(&format!("function {name}"), line)].into_iter().chain(callee.cloned());
            assert_eq!(told(&report).1, places.collect::<Vec<_>>(), "{p} {name}\n{}", report.text());
            let first = &report.failure.as_ref().unwrap().stack[0];
            assert!(first.note.as_ref().is_some_and(|n| n.contains(note)), "{p} {name}\n{}", report.text());
            assert!(report.caught.is_empty(), "{p} {name}\n{}", report.text());
        }

        // Every frame returned, and Foundry fails the test for a call that did not come.
        let report = run("test_call", "1 failed");
        assert!(
            report.failure.is_none() && report.warnings.iter().any(|w| w.contains("vm.expectCall")),
            "{}",
            report.text()
        );

        // A mocked call runs no code, and a prank changes no result.
        for (name, frames) in [("test_mocked", 2), ("test_pranked", 2)] {
            let report = run(name, "1 failed");
            assert_eq!(told(&report).1.last(), Some(&bad), "{p} {name}\n{}", report.text());
            assert_eq!((report.frames.len(), handled(&report)), (frames, vec![]), "{p} {name}");
        }
        let report = run("test_mock_reverts", "1 failed");
        assert_eq!(
            (report.frames.len(), told(&report).1),
            (1, vec![foundry.at("function test_mock_reverts", "p.pause()")])
        );
    }
}

/// Two accounts with the code of an earlier build. What one of them ran is in the new build too.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_FORGE"]
fn an_artifact_that_fits_one_account_does_not_answer_for_another() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    let old = project.source("contract.barchan");
    for p in Profile::ALL {
        fs::write(project.dir.join("contract.barchan"), &old).unwrap();
        project.build(p);
        let foundry = Foundry::new(tmp.path(), &project, p, CHEATS);
        let (one, both) = (foundry.dump("test_pauses", "1 failed"), foundry.dump("test_stale", "1 failed"));
        fs::write(project.dir.join("contract.barchan"), old.replace("revert Bad(9);", "revert Bad(8);")).unwrap();
        project.build(p);
        let artifact = [project.artifact(p)];
        let report = explain(&one, &artifact);
        assert_eq!(report.frames[1].identified_by, "executed_instructions", "{p}\n{}", report.text());
        let refused = debug::run(&both, &artifact, &[], &common::tools().0).err().unwrap_or_else(|| panic!("{p}"));
        assert!(refused.to_string().contains("is not that of any artifact"), "{p} {refused:#}");
    }
}

/// Nothing from another build is used to name a place, and a moved expression is found where it went.
#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn what_is_not_from_one_build_is_refused() {
    let tmp = tempfile::tempdir().unwrap();
    let vault = Project::nested(tmp.path(), "vault");
    let node = start();
    for p in Profile::ALL {
        let original = vault.source("fees.barchan");
        let account = deploy(&node, &vault.creation(p));
        let withdraw = call("withdraw(uint256,uint256)", &numbers(&[7, 8]));
        let hash = send(&node, Some(&account), &withdraw, json!({}));
        let dir = vault.artifact(p);
        let debug = |hash: &str| {
            let (code, out) =
                cli(&["debug", "--rpc-url", node.url(), "--tx", hash, "--artifact", dir.to_str().unwrap()]);
            (code, out["diagnostic"]["message"].as_str().unwrap_or_default().to_owned(), out)
        };
        let fails_at = |out: &Value| {
            let place = &out["result"]["failure"]["stack"].as_array().unwrap().last().unwrap()["place"];
            (place["path"].clone(), place["line"].clone(), place["column"].clone())
        };
        let (code, _, out) = debug(&hash);
        assert_eq!((code, fails_at(&out)), (0, (json!("fees.barchan"), json!(6), json!(16))));

        // Moving the expression without a rebuild.
        let moved =
            original.replacen("        return", "        // Two lines\n        // lower.\n        return   ", 1);
        assert_ne!(original, moved);
        fs::write(vault.dir.join("fees.barchan"), &moved).unwrap();
        let (code, message, out) = debug(&hash);
        assert_eq!((code, &out["diagnostic"]["category"]), (11, &json!("stale_source_map")), "{out}");
        assert!(message.contains("fees.barchan changed since"), "{message}");
        assert!(out["diagnostic"]["location"]["file"].as_str().unwrap().ends_with("vault/fees.barchan"));
        fs::remove_file(vault.dir.join("fees.barchan")).unwrap();
        let (code, message, _) = debug(&hash);
        assert!(code == 11 && message.contains("is missing"), "{message}");

        // Comments and spaces change no bytecode, so the new build answers for the old transaction, at the new place.
        fs::write(vault.dir.join("fees.barchan"), &moved).unwrap();
        vault.build(p);
        let (code, _, out) = debug(&hash);
        assert_eq!((code, fails_at(&out)), (0, (json!("fees.barchan"), json!(8), json!(19))), "{p}");

        // Another contract of the same name and entry point: its build does not answer for this account.
        fs::write(vault.dir.join("fees.barchan"), original.replace("amount - fee;", "amount - fee * 2;")).unwrap();
        vault.build(p);
        let (code, message, out) = debug(&hash);
        assert_eq!((code, &out["diagnostic"]["category"]), (11, &json!("stale_source_map")), "{out}");
        assert!(message.contains("is not that of any artifact"), "{message}");

        // A build whose bytecode is not that of its sources, resealed so that its digests agree.
        fs::write(vault.dir.join("fees.barchan"), &original).unwrap();
        vault.build(p);
        assert_eq!(debug(&hash).0, 0);
        let runtime = fs::read_to_string(dir.join("runtime.hex")).unwrap();
        let mut manifest = common::manifest(&dir);
        let other = runtime.replacen("5f", "5e", 1);
        assert_ne!(runtime, other);
        fs::write(dir.join("runtime.hex"), &other).unwrap();
        manifest["outputs"]["runtime.hex"]["sha256"] = json!(sha256_hex(other.as_bytes()));
        common::write_manifest(&dir, &manifest);
        let (code, message, _) = debug(&hash);
        assert!(code != 0 && !message.is_empty(), "{message}");
        vault.build(p);
    }
    let dir = vault.artifact(Profile::Default);
    let not_a_dump = dir.join("abi.json");
    let (code, out) =
        cli(&["debug", "--forge-dump", not_a_dump.to_str().unwrap(), "--artifact", dir.to_str().unwrap()]);
    assert_eq!((code, &out["diagnostic"]["category"]), (4, &json!("config_error")), "{out}");
}

/// A block's gas pays for millions of steps, and a node needs longer to trace them than for any other request.
#[test]
#[ignore = "waits longer than other requests may take, and needs BARCHAN_SOLC"]
fn a_trace_may_take_longer_than_other_requests() {
    let tmp = tempfile::tempdir().unwrap();
    let project = Project::merged(tmp.path());
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let creation = format!("0x{}{}", hex::encode(project.creation(Profile::Default)), word(1));
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let mut reader = BufReader::new(stream.unwrap());
            let mut size = 0;
            loop {
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                if let Some(n) = line.to_lowercase().strip_prefix("content-length:") {
                    size = n.trim().parse().unwrap();
                }
                if line.trim().is_empty() {
                    break;
                }
            }
            let mut body = vec![0; size];
            reader.read_exact(&mut body).unwrap();
            let asked: Value = serde_json::from_slice(&body).unwrap();
            let result = match asked["method"].as_str().unwrap() {
                "eth_getTransactionByHash" => {
                    json!({ "from": format!("0x{:040x}", 1), "nonce": "0x0", "to": null, "input": creation })
                }
                "eth_getTransactionReceipt" => json!({ "blockNumber": "0x1", "contractAddress": null }),
                _ => {
                    std::thread::sleep(std::time::Duration::from_secs(17));
                    json!({ "structLogs": [{ "pc": 0, "op": "CALLVALUE", "depth": 1, "stack": [] }] })
                }
            };
            let answer = json!({ "jsonrpc": "2.0", "id": asked["id"], "result": result }).to_string();
            let head = format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", answer.len());
            reader.get_mut().write_all((head + &answer).as_bytes()).unwrap();
        }
    });
    let input = Input::Transaction { rpc_url: url, hash: "0x1".to_owned() };
    let report = explain(&input, &[project.artifact(Profile::Default)]);
    assert_eq!(report.frames[0].outcome, "halted");
}

//! RFC 0033: `barchan evidence` and `barchan verify` for programs.
//!
//! The tests that aren't ignored run with a fake solc, whose bytecode is a digest of its input, and a stand-in for
//! `verification/spec.sh`. They check what `verify` does with each answer, not whether an answer is right. The ignored
//! ones use the pinned tools: the first solc and Anvil, and those in `full_toolchain` also Lean or Rattle.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use barchan::artifacts::{self, sha256_hex};
use barchan::tools::anvil::Node;
use barchan::tools::solc::Profile;
use barchan::verify::PROGRAM_EVIDENCE_SCHEMA;
use common::workspace::{Workspace, proved_batch};

const RATTLE_CLAIMS: [&str; 3] = ["source_proof", "verdict_mir_correspondence", "guard_proof"];

/// Answers with the files that a test puts beside it: `refusal` on stderr, or `report.json`. It records its arguments.
const STAND_IN: &str = r#"#!/bin/sh
here=$(dirname "$0")
printf '%s\n' "$@" >"$here/args"
[ ! -f "$here/refusal" ] || { cat "$here/refusal" >&2; exit 2; }
while [ "$1" != --out ]; do shift; done
mkdir "$2" && cp "$here/report.json" "$2/report.json"
"#;

/// Puts the example `tariff` into `ws`.
fn write_tariff(ws: &Workspace) {
    for file in ["contract.barchan", "SPEC"] {
        ws.write(&format!("tariff/{file}"), &common::example("tariff", file));
    }
}

/// The `barchan.verification/1` report of a `verify` command, whatever its verdict.
fn verify_report(ws: &Workspace, args: &[&str]) -> Value {
    let (v, code) = ws.report(args);
    let report = if code == Some(0) { &v["result"] } else { &v["diagnostic"]["details"] };
    assert_eq!(report["verdict"], if code == Some(0) { "pass" } else { "fail" }, "{v:#}");
    report.clone()
}

/// The example `tariff`, built by the fake solc, with a stand-in for Lean that proves it.
struct Tariff(Workspace);

impl Tariff {
    fn new() -> Tariff {
        let ws = Workspace::new();
        write_tariff(&ws);
        ws.ok(&["build", "tariff"]);
        ws.write("lean/check.sh", "");
        common::write_executable(&ws.path("lean/spec.sh"), STAND_IN);
        let t = Tariff(ws);
        t.prove("out/tariff");
        t
    }

    /// Makes the stand-in report a proof of the current SPEC and of the bytes in `build`.
    fn prove(&self, build: &str) {
        let spec = fs::read(self.0.path("tariff/SPEC")).unwrap();
        let sha = |file: &str| sha256_hex(&read_hex(&self.0.path(build).join(file)));
        let source = json!({ "implementation": { "function": "Tariff.quote", "file": "contract.barchan", "line": 24 },
                             "reaches": { "functions": ["Tariff.quote", "Tariff.rate"], "items": [] } });
        let report = json!({
            "schema": "barchan.spec-report/1",
            "result": "proved",
            "theorem": "SpecProof.verified",
            "statement": "Verified model creation runtime",
            "specification": { "name": "Tariff", "sha256": sha256_hex(&spec), "invariants": [] },
            "artifact": {
                "creation_bytes_sha256": sha("creation.hex"),
                "runtime_bytes_sha256": sha("runtime.hex"),
            },
            "covers": { "creation": null, "storage": [],
                        "entries": [{ "signature": "quote(uint64,uint8)", "source": source }] },
            "domain": ["every call"],
            "assumptions": ["enough gas"],
            "kernel_check": { "axioms": ["propext"], "leanchecker": "ok: SpecProof" },
        });
        common::write_json(&self.0.path("lean/report.json"), &report);
    }

    /// Makes the stand-in refuse with `lines` on stderr.
    fn refuse(&self, lines: &str) {
        self.0.write("lean/refusal", lines);
    }

    /// A saved proof's files, as `spec.sh --save` names them, for the build in `out/tariff`.
    fn save_proof(&self) {
        let m = common::read_json(&self.0.path("lean/report.json"));
        let head = json!({
            "schema": "barchan.spec-proof/2",
            "spec_sha256": m["specification"]["sha256"],
            "runtime_bytes_sha256": m["artifact"]["runtime_bytes_sha256"],
            "creation_bytes_sha256": m["artifact"]["creation_bytes_sha256"],
            "create_parts": 1,
            "call_parts": 2,
        });
        self.0.write("saved/proof.json", &head.to_string());
        for name in ["Create.split", "Create0.part", "Call.split", "Call0.part", "Call1.part"] {
            self.0.write(&format!("saved/{name}"), name);
        }
    }

    fn package(&self) {
        self.save_proof();
        self.0.ok(&["evidence", "tariff", "--out", "bundle", "--proof", "saved"]);
    }

    /// The `barchan.verification/1` report of `evidence`.
    fn verify(&self, evidence: &str, args: &[&str]) -> Value {
        let base = ["verify", "tariff", "--evidence", evidence, "--verification", "lean"];
        verify_report(&self.0, &[&base[..], args].concat())
    }

    fn claim(&self, evidence: &str, args: &[&str], name: &str) -> (String, String) {
        outcome(&self.verify(evidence, args), name)
    }
}

/// A claim's status and code.
fn outcome(report: &Value, claim: &str) -> (String, String) {
    let c = &report["claims"][claim];
    let text = |v: &Value| v.as_str().unwrap_or_default().to_owned();
    (text(&c["status"]), text(&c["code"]))
}

fn is(status: &str, code: &str) -> (String, String) {
    (status.to_owned(), code.to_owned())
}

fn read_hex(path: &Path) -> Vec<u8> {
    hex::decode(fs::read_to_string(path).unwrap().trim().trim_start_matches("0x")).unwrap()
}

/// Copies the flat directory `from` to the new directory `to`.
fn copy_flat(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
    }
}

/// Records the digests that the bundle's files have now, as someone who edits both would.
fn reseal(bundle: &Path) {
    let path = bundle.join("evidence.json");
    let mut m = common::read_json(&path);
    m["specification"]["sha256"] = sha256_hex(&fs::read(bundle.join("SPEC")).unwrap()).into();
    let proof = fs::read_dir(bundle.join("proof")).unwrap().map(|e| {
        let e = e.unwrap();
        (format!("proof/{}", e.file_name().to_str().unwrap()), Value::from(sha256_hex(&fs::read(e.path()).unwrap())))
    });
    m["proof_files"] = Value::Object(proof.collect());
    common::write_json(&path, &m);
}

#[test]
fn a_program_and_its_proof_are_packaged_and_verified() {
    let t = Tariff::new();
    t.package();
    let evidence = fs::read_to_string(t.0.path("bundle/evidence.json")).unwrap();
    assert!(!evidence.contains(t.0.dir.path().to_str().unwrap()), "the bundle names no absolute path");
    let evidence: Value = serde_json::from_str(&evidence).unwrap();
    assert_eq!(evidence["schema"], PROGRAM_EVIDENCE_SCHEMA);
    let spec = common::example("tariff", "SPEC");
    assert_eq!(evidence["specification"], json!({ "file": "SPEC", "sha256": sha256_hex(spec.as_bytes()) }));
    assert_eq!(evidence["proof_files"]["proof/Call1.part"], sha256_hex(b"Call1.part"));
    for command in ["verify_offline", "verify_deployed"] {
        assert!(evidence["replay"][command].as_str().unwrap().contains("--require-lean-proof"), "{evidence:#}");
    }

    let report = t.verify("bundle", &["--require-lean-proof"]);
    for claim in RATTLE_CLAIMS {
        assert_eq!(outcome(&report, claim), is("unchecked", "NO_RATTLE_ITEMS"), "{claim}");
    }
    for claim in ["artifact_integrity", "artifact_reproduction", "lean_runtime_proof"] {
        assert_eq!(outcome(&report, claim), is("pass", ""), "{claim}");
    }
    assert_eq!(report["identities"], evidence["identities"]);
    let lean = &report["claims"]["lean_runtime_proof"]["details"];
    assert_eq!((&lean["proof"], &lean["theorem"]), (&json!("replayed"), &json!("SpecProof.verified")));
    assert_eq!(lean["specification"]["text"], spec);
    assert_eq!(lean["assumptions"], json!(["enough gas"]));
    let human = t.0.human(&["verify", "tariff", "--evidence", "bundle", "--verification", "lean"]);
    for line in [
        "covers:  quote(uint64,uint8): Tariff.quote at contract.barchan:24; functions: Tariff.quote, Tariff.rate; items: none",
        "covers:  creation: no constructor",
        "domain:  every call",
        "assumes: enough gas",
        &sha256_hex(spec.as_bytes()),
    ] {
        assert!(human.contains(line), "`{line}` is missing:\n{human}");
    }

    // The plain artifact directory is evidence too. It has no proof, so one is searched for.
    let report = t.verify("out/tariff", &[]);
    assert_eq!(report["claims"]["lean_runtime_proof"]["details"]["proof"], "searched");
    assert!(!fs::read_to_string(t.0.path("lean/args")).unwrap().contains("--proof"));
}

#[test]
fn every_reason_for_no_proof_has_its_own_code() {
    let t = Tariff::new();
    let lean = |args: &[&str]| t.claim("out/tariff", args, "lean_runtime_proof");
    for (code, without) in [
        ("PROOF_UNSUPPORTED", "unchecked"),
        ("PROOF_EXHAUSTED", "unchecked"),
        ("PROOF_MISSING", "fail"),
        ("PROOF_DIFFERS", "fail"),
        ("PROOF_INVARIANT", "fail"),
        ("PROOF_SPEC", "fail"),
        ("PROOF_RUNTIME", "fail"),
        ("PROOF_CREATION", "fail"),
        ("PROOF_REJECTED", "fail"),
        ("SPEC_ABI", "fail"),
    ] {
        t.refuse(&format!("MISMATCH {code}: quote: why\n  when arg0 = 0\n"));
        assert_eq!(lean(&[]), is(without, code));
        assert_eq!(lean(&["--require-lean-proof"]), is("fail", code));
    }
    let report = t.verify("out/tariff", &["--require-lean-proof"]);
    let details = &report["claims"]["lean_runtime_proof"]["details"];
    assert_eq!(
        details["mismatches"],
        json!([{ "code": "SPEC_ABI", "detail": "quote: why", "path": ["when arg0 = 0"] }])
    );
    assert_eq!(details["specification"]["file"], "SPEC");
    fs::remove_file(t.0.path("lean/refusal")).unwrap();

    assert_eq!(lean(&["--skip-lean"]), is("unchecked", "SKIPPED_BY_FLAG"));
    // A report about other bytes, another specification or a forbidden axiom proves nothing here.
    let good = common::read_json(&t.0.path("lean/report.json"));
    for (pointer, value, code) in [
        ("/artifact/runtime_bytes_sha256", json!("0"), "LEAN_BINDING_MISMATCH"),
        ("/artifact/creation_bytes_sha256", json!("0"), "LEAN_BINDING_MISMATCH"),
        ("/specification/sha256", json!("0"), "LEAN_BINDING_MISMATCH"),
        ("/kernel_check/axioms", json!(["propext", "sorryAx"]), "AXIOM_FORBIDDEN"),
        ("/kernel_check/leanchecker", json!("skipped"), "KERNEL_CHECK"),
        ("/theorem", json!("Other.verified"), "KERNEL_CHECK"),
    ] {
        let mut bad = good.clone();
        *bad.pointer_mut(pointer).unwrap() = value;
        common::write_json(&t.0.path("lean/report.json"), &bad);
        assert_eq!(lean(&[]), is("fail", code), "{pointer}");
    }
}

/// A specification has one value per storage slot and one word per argument, and its events have a signature topic. The
/// reviewer's sources say that a program has something else, whatever the evidence and a saved proof are about.
fn assert_no_lean_proof(clause: &str, member: &str, reason: &str) {
    let t = Tariff::new();
    t.package();
    t.0.edit("tariff/contract.barchan", "contract Tariff {", &format!("contract Tariff {clause}{{\n    {member}"));
    for evidence in ["out/tariff", "bundle"] {
        assert_eq!(t.claim(evidence, &[], "lean_runtime_proof"), is("unchecked", "PROOF_UNSUPPORTED"), "{reason}");
        let required = t.claim(evidence, &["--require-lean-proof"], "lean_runtime_proof");
        assert_eq!(required, is("fail", "PROOF_UNSUPPORTED"), "{reason}: {evidence}");
    }
    let text = t.verify("out/tariff", &[])["claims"]["lean_runtime_proof"].to_string();
    assert!(text.contains(reason), "{reason}: {text}");
    assert!(!t.0.path("lean/args").exists(), "{reason}: spec.sh is never asked");
}

#[test]
fn a_partial_slot_or_an_anonymous_event_has_no_lean_proof() {
    assert_no_lean_proof("layout packed ", "storage s: bytes4;", "the field `s`");
    let anonymous = "event E(a: uint8) anonymous;\n    fn more() external { emit E(1); }";
    assert_no_lean_proof("", anonymous, "the event `E(uint8)` is anonymous");
    assert_no_lean_proof("", "immutable s: uint256;", "the immutable `s` is in the code");
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_transient_or_compound_shape_has_no_lean_proof() {
    assert_no_lean_proof("", "storage s: string;", "the field `s` holds `string`");
    assert_no_lean_proof("", "storage transient s: uint256;", "the field `s` is transient");
    let array = "fn more(a: [uint8; 2]) external { require(a[0] > 0); }";
    assert_no_lean_proof("", array, "`more(uint8[2])` takes or returns");
}

/// No function uses the fields, so only the layout tells the contracts apart.
#[test]
fn evidence_for_another_layout_is_stale() {
    let t = Tariff::new();
    let source = t.0.path("tariff/contract.barchan");
    let text = fs::read_to_string(&source).unwrap();
    let laid = |clause: &str| {
        let fields = "layout {} {\n    storage a: uint256;\n    storage b: bytes4;\n".replace("{}", clause);
        let (before, after) = text.split_once("contract Tariff {\n").unwrap();
        fs::write(&source, format!("{before}contract Tariff {fields}{after}")).unwrap();
    };
    laid("whole");
    t.0.ok(&["build", "tariff"]);
    t.prove("out/tariff");
    t.package();
    let claims = |evidence: &str| {
        let report = t.verify(evidence, &["--require-lean-proof"]);
        ["artifact_integrity", "artifact_reproduction", "lean_runtime_proof"].map(|c| outcome(&report, c))
    };
    let pass = || is("pass", "");
    assert_eq!(claims("bundle"), [pass(), pass(), pass()]);
    laid("whole at 3");
    assert_eq!(claims("bundle"), [pass(), is("fail", "STALE_SOURCES"), is("fail", "LEAN_BINDING_MISMATCH")]);
    laid("packed");
    assert_eq!(claims("bundle"), [pass(), is("fail", "STALE_SOURCES"), is("fail", "PROOF_UNSUPPORTED")]);

    // Evidence that calls the old layout by the new name, or leaves the rule out, does not follow from its sources.
    laid("whole");
    for edit in [
        |m: &mut Value| m["layout"]["rule"] = "packed".into(),
        |m: &mut Value| {
            m.as_object_mut().unwrap().remove("layout");
        },
    ] {
        let dir = t.0.path("edited");
        let _ = fs::remove_dir_all(&dir);
        copy_flat(&t.0.path("out/tariff"), &dir);
        let mut m = common::manifest(&dir);
        edit(&mut m);
        common::write_manifest(&dir, &m);
        assert_eq!(claims("edited")[0], is("fail", "MANIFEST_DERIVED_MISMATCH"));
    }
}

/// A specification says that value and unknown selectors revert. A program that does something else with them is
/// refused by the reviewer's own sources, whatever the evidence says about itself and with any saved proof.
#[test]
fn a_program_that_takes_value_or_other_selectors_has_no_lean_proof() {
    const QUOTE: &str = "fn quote(";
    for (from, to, reason) in [
        (
            "external pure -> (uint256, uint256)",
            "external payable -> (uint256, uint256)",
            "`quote(uint64,uint8)` is payable",
        ),
        (QUOTE, "constructor() payable { }\n    fn quote(", "the constructor is payable"),
        (QUOTE, "receive() external payable { }\n    fn quote(", "`receive` takes calls without calldata"),
        (QUOTE, "fallback() external { }\n    fn quote(", "`fallback` takes calls that no entry point does"),
    ] {
        let t = Tariff::new();
        // The stand-in proves whatever bytes it gets, as a driver that ignored the new form would.
        t.package();
        assert_eq!(t.claim("bundle", &["--require-lean-proof"], "lean_runtime_proof"), is("pass", ""));
        fs::remove_file(t.0.path("lean/args")).unwrap();

        t.0.edit("tariff/contract.barchan", from, to);
        t.0.ok(&["build", "tariff"]);
        t.prove("out/tariff");
        t.save_proof();
        t.0.ok(&["evidence", "tariff", "--out", "taking", "--proof", "saved"]);
        // A manifest that hides the form.
        copy_flat(&t.0.path("out/tariff"), &t.0.path("hidden"));
        let mut m = common::manifest(&t.0.path("hidden"));
        for section in ["receive", "fallback"] {
            m.as_object_mut().unwrap().remove(section);
        }
        m["endpoints"][0]["mutability"] = "pure".into();
        if let Some(constructor) = m["constructor"].as_object_mut() {
            constructor.remove("mutability");
        }
        common::write_manifest(&t.0.path("hidden"), &m);

        // The old bundle is evidence for other sources, and its proof is no more use.
        for evidence in ["out/tariff", "taking", "hidden", "bundle"] {
            let lean = |args: &[&str]| t.claim(evidence, args, "lean_runtime_proof");
            assert_eq!(lean(&[]), is("unchecked", "PROOF_UNSUPPORTED"), "{reason}: {evidence}");
            assert_eq!(lean(&["--require-lean-proof"]), is("fail", "PROOF_UNSUPPORTED"), "{reason}: {evidence}");
        }
        let report = t.verify("out/tariff", &["--require-lean-proof"]);
        assert_eq!(report["failed_claims"], json!(["lean_runtime_proof"]), "{reason}");
        let text = report["claims"]["lean_runtime_proof"].to_string();
        assert!(text.contains(reason), "{reason}: {text}");
        // Without a specification the reason is still the one that no specification could remove.
        fs::remove_file(t.0.path("tariff/SPEC")).unwrap();
        assert_eq!(t.claim("out/tariff", &[], "lean_runtime_proof"), is("unchecked", "PROOF_UNSUPPORTED"));
        assert!(!t.0.path("lean/args").exists(), "{reason}: spec.sh is never asked");
    }
}

/// The theorem is about bytes, and `build.json` says which slot a field of the specification is. So a proof with the slots of
/// two fields exchanged is right, and says something else.
#[test]
fn a_manifest_that_gives_the_specification_another_meaning_has_no_lean_proof() {
    let t = Tariff::new();
    let members = "contract Tariff {\n    storage fee: uint256;\n    storage cap: uint256;\n    constructor(x: uint256) { fee = x; }";
    t.0.edit("tariff/contract.barchan", "contract Tariff {", members);
    t.0.ok(&["build", "tariff"]);
    // The stand-in proves whatever it is asked.
    t.prove("out/tariff");
    let lean = |evidence: &str, args: &[&str]| t.claim(evidence, args, "lean_runtime_proof");
    assert_eq!(lean("out/tariff", &["--require-lean-proof"]), is("pass", ""));
    fs::remove_file(t.0.path("lean/args")).unwrap();

    let mut slots_exchanged = common::manifest(&t.0.path("out/tariff"));
    slots_exchanged["storage"][0]["slot"] = 1.into();
    slots_exchanged["storage"][1]["slot"] = 0.into();
    let edits: [(&str, Value); 7] = [
        ("storage", slots_exchanged["storage"].clone()),
        ("storage", json!([])),
        ("immutables", json!([{ "name": "fee", "contract": "Tariff", "type": "uint256" }])),
        ("endpoints", json!([])),
        ("constructor", Value::Null),
        ("receive", json!({})),
        ("fallback", json!({})),
    ];
    // Without solc there is no reproduced build to compare with, and the sources still say what the manifest must.
    let without_solc = ["--solc", "/nonexistent"];
    for (section, value) in edits {
        copy_flat(&t.0.path("out/tariff"), &t.0.path("tampered"));
        let mut m = common::manifest(&t.0.path("tampered"));
        m[section] = value;
        common::write_manifest(&t.0.path("tampered"), &m);
        for args in [&[][..], &without_solc] {
            let report = t.verify("tampered", args);
            assert_eq!(outcome(&report, "lean_runtime_proof"), is("fail", "LEAN_BINDING_MISMATCH"), "{section}");
            assert_eq!(report["claims"]["lean_runtime_proof"]["details"]["section"], section);
        }
    }
    assert!(!t.0.path("lean/args").exists(), "spec.sh is never asked");
    let report = t.verify("out/tariff", &without_solc);
    assert_eq!(outcome(&report, "artifact_reproduction").0, "fail");
    assert_eq!(outcome(&report, "lean_runtime_proof"), is("pass", ""));
}

#[test]
fn the_specification_is_the_reviewers() {
    let t = Tariff::new();
    t.package();
    let lean = |evidence: &str, args: &[&str]| t.claim(evidence, args, "lean_runtime_proof");
    t.0.edit("tariff/SPEC", "? 200 : 250", "? 200 : 251");
    assert_eq!(lean("bundle", &[]), is("fail", "SPEC_MISMATCH"));
    // The stand-in still reports a proof of the old specification.
    assert_eq!(lean("out/tariff", &[]), is("fail", "LEAN_BINDING_MISMATCH"));

    fs::remove_file(t.0.path("tariff/SPEC")).unwrap();
    assert_eq!(lean("bundle", &[]), is("fail", "SPEC_MISMATCH"));
    assert_eq!(lean("out/tariff", &[]), is("unchecked", "SPEC_MISSING"));
    assert_eq!(lean("out/tariff", &["--require-lean-proof"]), is("fail", "SPEC_MISSING"));
    // Evidence without a specification is still evidence of the build.
    t.0.ok(&["evidence", "tariff", "--out", "bare"]);
    write_tariff(&t.0);
    let report = t.verify("bare", &[]);
    assert_eq!(
        report["claims"]["lean_runtime_proof"]["detail"], "the evidence has no regular file SPEC, but the project does",
        "{report:#}"
    );
    fs::remove_file(t.0.path("tariff/SPEC")).unwrap();
    let report = t.verify("bare", &[]);
    assert_eq!(outcome(&report, "artifact_integrity"), is("pass", ""));
    assert_eq!(outcome(&report, "lean_runtime_proof"), is("unchecked", "SPEC_MISSING"));
}

#[test]
fn a_changed_bundle_fails_its_integrity() {
    let t = Tariff::new();
    t.package();
    let at = |rel: &str| t.0.path("bundle").join(rel);
    let integrity = || t.claim("bundle", &["--skip-lean"], "artifact_integrity");
    assert_eq!(integrity(), is("pass", ""));
    for rel in ["SPEC", "proof/Call0.part", "artifacts/tariff/abi.json"] {
        let good = fs::read(at(rel)).unwrap();
        fs::write(at(rel), "other").unwrap();
        assert_eq!(integrity(), is("fail", "DIGEST_MISMATCH"), "{rel} changed");
        fs::remove_file(at(rel)).unwrap();
        assert_eq!(integrity(), is("fail", "DIGEST_MISMATCH"), "{rel} removed");
        fs::write(at(rel), good).unwrap();
    }
    for rel in ["notes", "proof/Call2.part"] {
        fs::write(at(rel), "").unwrap();
        assert_eq!(integrity(), is("fail", "DIGEST_MISMATCH"), "{rel} added");
        fs::remove_file(at(rel)).unwrap();
    }
    assert_eq!(integrity(), is("pass", ""));
    let edit = |edit: fn(&mut Value)| {
        let mut m = common::read_json(&at("evidence.json"));
        edit(&mut m);
        common::write_json(&at("evidence.json"), &m);
    };
    edit(|m| m["identities"]["program"]["contract"] = "Other".into());
    assert_eq!(integrity(), is("fail", "EVIDENCE_IDENTITY_MISMATCH"));
}

/// A copy of a bundle would follow a link out of it and wait for ever at a pipe.
#[test]
fn links_and_pipes_in_a_bundle_fail_its_integrity_and_never_reach_lean() {
    let t = Tariff::new();
    t.package();
    // The stand-in fails if it is given anything but regular files.
    let script = STAND_IN.replacen("\n", "\n[ -z \"$(find \"$1\" \"$5\" -mindepth 1 ! -type f)\" ] || exit 1\n", 1);
    common::write_executable(&t.0.path("lean/spec.sh"), &script);
    for dir in ["artifacts/tariff", "proof"] {
        let extra = t.0.path("bundle").join(dir).join("extra");
        let link = || std::os::unix::fs::symlink("/etc/hostname", &extra).unwrap();
        let pipe = || assert!(Command::new("mkfifo").arg(&extra).status().unwrap().success());
        for make in [&link as &dyn Fn(), &pipe] {
            make();
            let report = t.verify("bundle", &[]);
            assert_eq!(outcome(&report, "artifact_integrity"), is("fail", "DIGEST_MISMATCH"), "{dir}");
            assert_eq!(outcome(&report, "lean_runtime_proof"), is("pass", ""), "{dir}");
            fs::remove_file(&extra).unwrap();
        }
    }
}

#[test]
fn an_old_report_does_not_outlive_a_run_that_ends_early() {
    let t = Tariff::new();
    let out = t.0.path("report.json");
    let args =
        |evidence| ["verify", "tariff", "--evidence", evidence, "--verification", "lean", "--out", "report.json"];
    t.0.ok(&args("out/tariff"));
    let old = fs::read(&out).unwrap();
    t.0.fails(&args("nowhere"));
    assert!(!out.exists(), "after evidence that does not exist");

    fs::write(&out, old).unwrap();
    t.0.write("tariff/contract.barchan", "contract");
    t.0.fails(&args("out/tariff"));
    assert!(!out.exists(), "after a source that does not parse");

    t.0.ok(&["init", "old"]);
    fs::rename(t.0.path("old/barchan.json"), t.0.path("old/rattle-evm.json")).unwrap();
    fs::write(&out, r#"{"schema": "barchan.verification/1", "verdict": "pass"}"#).unwrap();
    t.0.fails(&["verify", "old", "--evidence", "out/tariff", "--out", "report.json"]);
    assert!(!out.exists(), "after a project from before the rename");

    fs::write(&out, "{}").unwrap();
    t.0.fails(&args("out/tariff"));
    assert!(out.exists(), "a file that is not a report stays");
}

#[test]
fn only_a_matching_proof_of_a_proved_build_is_packaged() {
    let t = Tariff::new();
    t.save_proof();
    let refused = |args: &[&str]| {
        let d = t.0.fails(&[&["evidence", "tariff", "--out", "bundle"], args].concat());
        assert!(!t.0.path("bundle").exists());
        d["message"].as_str().unwrap().to_owned()
    };
    fs::remove_file(t.0.path("saved/Call1.part")).unwrap();
    assert!(refused(&["--proof", "saved"]).contains("exactly the files"));
    t.save_proof();
    let head = common::read_json(&t.0.path("saved/proof.json"));
    for schema in [json!("barchan.spec-proof/1"), Value::Null] {
        let mut other = head.clone();
        other["schema"] = schema.clone();
        common::write_json(&t.0.path("saved/proof.json"), &other);
        let message = refused(&["--proof", "saved"]);
        assert!(message.contains(&format!("has schema {schema}, expected")), "{message}");
    }
    t.save_proof();
    t.0.edit("tariff/SPEC", "? 200 : 250", "? 200 : 251");
    assert!(refused(&["--proof", "saved"]).contains("another specification"));
    t.0.edit("tariff/SPEC", "? 200 : 251", "? 200 : 250");
    t.0.ok(&["build", "tariff", "--profile", "optimized"]);
    assert!(refused(&["--proof", "saved", "--profile", "optimized"]).contains("other runtime bytes"));
    assert!(refused(&["--proof", "tariff", "--profile", "optimized"]).contains("no proof.json"));

    let mir = common::fixture("lang/real-batch_lib.txt");
    let batch = common::example_dir("batch");
    let batch = batch.to_str().unwrap();
    t.0.ok(&["translate", mir.to_str().unwrap(), "--program", batch, "--out", "out"]);
    let d = t.0.fails(&["evidence", batch, "--build-out", "out", "--out", "bundle"]);
    assert!(d["message"].as_str().unwrap().contains("`unchecked`"), "{d:#}");
}

#[test]
fn a_build_that_the_sources_do_not_give_is_not_reproduced() {
    let t = Tariff::new();
    let reproduction = |evidence: &str| t.claim(evidence, &["--skip-lean"], "artifact_reproduction");
    let tampered = |name: &str, edit: &dyn Fn(&Path, &mut Value)| {
        let dir = t.0.path(name);
        copy_flat(&t.0.path("out/tariff"), &dir);
        let mut m = common::manifest(&dir);
        edit(&dir, &mut m);
        let names: Vec<String> = m["outputs"].as_object().unwrap().keys().cloned().collect();
        for file in names {
            m["outputs"][&file]["sha256"] = sha256_hex(&fs::read(dir.join(&file)).unwrap()).into();
        }
        common::write_manifest(&dir, &m);
        let report = t.verify(name, &["--skip-lean"]);
        (outcome(&report, "artifact_integrity"), outcome(&report, "artifact_reproduction"))
    };
    let intact = is("pass", "");
    let zeros = |dir: &Path, file: &str| fs::write(dir.join(file), "0x00\n").unwrap();
    assert_eq!(
        tampered("runtime", &|dir, _| zeros(dir, "runtime.hex")),
        (intact.clone(), is("fail", "RUNTIME_REPRODUCTION_MISMATCH"))
    );
    assert_eq!(
        tampered("creation", &|dir, _| zeros(dir, "creation.hex")),
        (intact.clone(), is("fail", "CREATION_REPRODUCTION_MISMATCH"))
    );
    let relabeled = |_: &Path, m: &mut Value| m["evm"] = artifacts::evm(Profile::Optimized);
    assert_eq!(tampered("relabeled", &relabeled), (intact, is("fail", "PROFILE_MISMATCH")));
    let derived = is("fail", "MANIFEST_DERIVED_MISMATCH");
    let coverage = |_: &Path, m: &mut Value| m["coverage"]["program_code"]["status"] = "proved".into();
    assert_eq!(tampered("coverage", &coverage), (derived.clone(), derived.clone()));
    let abi = |dir: &Path, _: &mut Value| fs::write(dir.join("abi.json"), "[]\n").unwrap();
    assert_eq!(tampered("abi", &abi), (derived, is("fail", "ABI_MISMATCH")));

    // The optimized build of the same sources is reproduced under its own profile.
    t.0.ok(&["build", "tariff", "--profile", "optimized", "--out", "opt"]);
    assert_eq!(reproduction("opt/tariff"), is("pass", ""));
    t.0.edit("tariff/contract.barchan", "BASE: uint256 = 250", "BASE: uint256 = 251");
    assert_eq!(reproduction("out/tariff"), is("fail", "STALE_SOURCES"));
}

#[test]
fn deployed_code_of_another_version_fails_only_the_deployment_check() {
    let t = Tariff::new();
    t.package();
    let runtime = t.0.path("out/tariff/runtime.hex");
    let report = t.verify("bundle", &["--deployed-code-file", runtime.to_str().unwrap()]);
    assert_eq!(outcome(&report, "deployment_check"), is("pass", ""));
    t.0.write("other", "0x6001\n");
    let report = t.verify("bundle", &["--deployed-code-file", "other", "--require-lean-proof"]);
    assert_eq!(report["failed_claims"], json!(["deployment_check"]));
    assert_eq!(outcome(&report, "deployment_check"), is("fail", "DEPLOYMENT_CODE_MISMATCH"));
}

#[test]
fn a_program_with_items_needs_their_fresh_proofs() {
    let t = Tariff::new();
    proved_batch(&t.0);
    // Without Bazel nothing about the items can be checked, whatever build.json records.
    let args = ["verify", "rattle/examples/batch", "--evidence", "out/batch", "--skip-lean"];
    let report = t.0.fails(&args)["details"].clone();
    assert_eq!(outcome(&report, "artifact_integrity"), is("pass", ""));
    assert_eq!(outcome(&report, "source_proof"), is("fail", "SOURCE_PROOF_FAILED"));
    for claim in ["verdict_mir_correspondence", "guard_proof", "artifact_reproduction"] {
        assert_eq!(outcome(&report, claim), is("fail", "BLOCKED_BY_SOURCE_PROOF"), "{claim}");
    }
}

#[test]
fn the_evidence_of_another_kind_of_project_is_refused() {
    let t = Tariff::new();
    let counter = common::publish(&t.0.path("out"), &common::fake_solc(&t.0.path("lean")), "real-counter", None);
    for (project, evidence) in [("tariff", counter.to_str().unwrap()), ("lean", "out/tariff")] {
        let d = t.0.fails(&["verify", project, "--evidence", evidence]);
        assert_eq!(d["category"], "config_error", "{d:#}");
        assert_eq!(d["next_action"], "Pass the evidence of this project.");
    }
}

/// `tariff` and, in a second workspace, the same with another base price, both built by the pinned solc.
fn two_tariffs(profile: &str) -> (Workspace, Workspace) {
    let (solc, _) = common::tools();
    let build = |edit: bool| {
        let mut ws = Workspace::new();
        ws.solc = solc.clone();
        write_tariff(&ws);
        if edit {
            ws.edit("tariff/contract.barchan", "BASE: uint256 = 250", "BASE: uint256 = 251");
        }
        ws.ok(&["build", "tariff", "--profile", profile]);
        ws
    };
    (build(false), build(true))
}

/// Verifies the evidence of one Tariff against its own deployment and against that of the other.
fn substitute_deployment(profile: &str, lean: &[&str], proved: (String, String)) {
    let (first, second) = two_tariffs(profile);
    first.ok(&["evidence", "tariff", "--profile", profile, "--out", "bundle"]);
    let node = Node::start_without_tracing(&common::tools().1).unwrap();
    let deploy = |ws: &Workspace| node.deploy(&read_hex(&ws.path("out/tariff/creation.hex"))).unwrap().0;
    let base = [&["verify", "tariff", "--evidence", "bundle", "--rpc-url", node.url(), "--address"], lean].concat();
    let at = |address: &str| {
        let mut args = base.clone();
        args.insert(7, address);
        first.report(&args)
    };
    let (own, code) = at(&deploy(&first));
    assert_eq!(code, Some(0), "{own:#}");
    let (other, _) = at(&deploy(&second));
    let report = &other["diagnostic"]["details"];
    assert_eq!(report["failed_claims"], json!(["deployment_check"]), "{report:#}");
    assert_eq!(outcome(report, "deployment_check"), is("fail", "DEPLOYMENT_CODE_MISMATCH"));
    // Nothing else changes: the deployed code says nothing about the evidence.
    for claim in ["artifact_integrity", "artifact_reproduction", "lean_runtime_proof"] {
        assert_eq!(outcome(report, claim), outcome(&own["result"], claim), "{claim}");
    }
    assert_eq!(outcome(report, "lean_runtime_proof"), proved);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_live_deployment_of_another_tariff_is_caught_under_both_profiles() {
    std::thread::scope(|s| {
        for profile in ["default", "optimized"] {
            s.spawn(move || substitute_deployment(profile, &["--skip-lean"], is("unchecked", "SKIPPED_BY_FLAG")));
        }
    });
}

/// The deployed code differs from `runtime.hex` where the immutables are. `verify` compares everything else and reports
/// their values, which it can't check.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_immutables_of_a_deployment_are_reported() {
    const VAULT: &str = "contract Vault {
        immutable public asset: address;
        immutable cap: uint64;
        immutable unread: bool;
        constructor(a: address, c: uint64) { asset = a; cap = c; unread = true; }
        fn twice() external view -> uint64 { require(cap > 1); return cap *% 2; }
        fn plain() external view -> uint64 { return cap; }
    }";
    let mut ws = Workspace::new();
    let anvil;
    (ws.solc, anvil) = common::tools();
    let node = Node::start_without_tracing(&anvil).unwrap();
    ws.write("vault/contract.barchan", VAULT);
    for profile in ["default", "optimized"] {
        let (out, bundle) = (format!("out-{profile}"), format!("bundle-{profile}"));
        ws.ok(&["build", "vault", "--profile", profile, "--out", &out]);
        ws.ok(&["evidence", "vault", "--profile", profile, "--build-out", &out, "--out", &bundle]);
        let creation = read_hex(&ws.path(&format!("{out}/vault/creation.hex")));
        let verify = |evidence: &str, target: &[&str]| {
            verify_report(&ws, &[&["verify", "vault", "--evidence", evidence, "--skip-lean"], target].concat())
        };
        let mut code = vec![];
        for cap in [7u8, 200] {
            let args = [&[0; 12][..], &[0xa5; 20], &[0; 31], &[cap]].concat();
            let address;
            (address, code) = node.deploy(&[creation.clone(), args].concat()).unwrap();
            let report = verify(&bundle, &["--rpc-url", node.url(), "--address", &address]);
            assert_eq!(report["failed_claims"], json!([]), "{report:#}");
            let deployed = &report["claims"]["deployment_check"];
            let word = |hex: String| format!("0x{hex:0>64}");
            let expected = json!([
                { "name": "Vault.asset", "type": "address", "value": word("a5".repeat(20)) },
                { "name": "Vault.cap", "type": "uint64", "value": word(format!("{cap:x}")) },
                { "name": "Vault.unread", "type": "bool", "value": null },
            ]);
            assert_eq!(deployed["details"]["immutables"], expected);
            let detail = deployed["detail"].as_str().unwrap();
            assert!(detail.contains("apart from its immutables, whose values were not checked"), "{detail}");
            assert!(detail.contains(&format!("Vault.cap: uint64 = {cap}")), "{detail}");
        }

        // Any other byte still has to be right, and so does the form of each value.
        let manifest = common::manifest(&ws.path(&format!("{out}/vault")));
        let place = |name: &str, i: usize| manifest["immutableReferences"][name][i]["start"].as_u64().unwrap() as usize;
        let check = |code: &[u8]| {
            ws.write("deployed", &format!("0x{}\n", hex::encode(code)));
            outcome(&verify(&bundle, &["--deployed-code-file", "deployed"]), "deployment_check")
        };
        let flipped = |at: usize| {
            let mut changed = code.clone();
            changed[at] ^= 1;
            changed
        };
        assert_eq!(check(&code), is("pass", ""));
        // Unoptimized code reads an immutable in one place, whatever calls it.
        let twice = manifest["immutableReferences"]["Vault.cap"].as_array().unwrap().len() > 1;
        assert_eq!(twice, profile == "optimized");
        let one_of_two = if twice { "fail" } else { "pass" };
        assert_eq!(check(&flipped(place("Vault.cap", 0) + 31)).0, one_of_two);
        for (at, code_of_failure) in [
            (place("Vault.cap", 0) - 1, "DEPLOYMENT_CODE_MISMATCH"),
            (place("Vault.cap", 0) + 32, "DEPLOYMENT_CODE_MISMATCH"),
            (place("Vault.cap", 0), "DEPLOYMENT_IMMUTABLE_INVALID"),
            (place("Vault.asset", 0) + 11, "DEPLOYMENT_IMMUTABLE_INVALID"),
        ] {
            assert_eq!(check(&flipped(at)), is("fail", code_of_failure), "{profile}: byte {at}");
        }
        assert_eq!(check(&code[..code.len() - 1]), is("fail", "DEPLOYMENT_CODE_MISMATCH"));

        // The places in the evidence count for nothing: those of the reviewer's own build do.
        let edit = |edit: &dyn Fn(&mut Value)| {
            let dir = ws.path("tampered");
            copy_flat(&ws.path(&format!("{out}/vault")), &dir);
            let mut m = common::manifest(&dir);
            edit(&mut m);
            common::write_manifest(&dir, &m);
            let report = verify("tampered", &["--deployed-code-file", "deployed"]);
            (outcome(&report, "artifact_integrity"), outcome(&report, "artifact_reproduction"))
        };
        ws.write("deployed", &format!("0x{}\n", hex::encode(&code)));
        let hidden = edit(&|m| drop(m["immutableReferences"].as_object_mut().unwrap().remove("Vault.cap")));
        assert_eq!(hidden, (is("pass", ""), is("fail", "IMMUTABLES_MISMATCH")));
        let invalid: [&dyn Fn(&mut Value); 4] = [
            &|m| drop(m.as_object_mut().unwrap().remove("immutableReferences")),
            &|m| m["immutableReferences"]["Vault.other"] = json!([]),
            &|m| m["immutableReferences"]["Vault.cap"][0]["start"] = 1.into(),
            &|m| m["immutables"] = json!([]),
        ];
        for change in invalid {
            assert_eq!(edit(change).0, is("fail", "MANIFEST_DERIVED_MISMATCH"));
        }
    }
}

mod full_toolchain {
    use super::*;

    /// Ends the message of a test whose tool is missing.
    const SKIP: &str = "or pass `--skip full_toolchain::`";

    #[test]
    #[ignore = "needs the pinned solc, Anvil and Lean (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn the_proof_of_a_tariff_holds_for_it_alone() {
        let lake = ["lean", "elan"].map(|d| common::repo(".toolchain").join(d).join("bin/lake"));
        assert!(
            lake.iter().any(|p| p.is_file()),
            "missing Lean's `lake`; run `scripts/setup-toolchain.sh --lean`, {SKIP}"
        );
        let (first, second) = two_tariffs("default");
        let run = |ws: &Workspace, script: &Path, args: &[&str]| {
            let out = Command::new(script).args(args).current_dir(ws.dir.path()).output().unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        };
        // The first run of spec.sh in a checkout checks the whole Lean project, which takes minutes. Later ones reuse that.
        let verification = first.path("lean");
        first.write("lean/check.sh", "");
        common::write_executable(
            &verification.join("spec.sh"),
            &format!("#!/bin/sh\nexec '{}' \"$@\" --jobs 2\n", common::repo("verification/spec.sh").display()),
        );
        let required = ["--require-lean-proof", "--verification", verification.to_str().unwrap()];
        let save = ["out/tariff", "--spec", "tariff/SPEC", "--out", "report", "--save", "saved"];
        run(&first, &verification.join("spec.sh"), &save);

        let lean = |ws: &Workspace, evidence: &str| {
            let report = verify_report(ws, &[&["verify", "tariff", "--evidence", evidence], &required[..]].concat());
            (outcome(&report, "lean_runtime_proof"), report["claims"]["lean_runtime_proof"]["details"]["proof"].clone())
        };
        // Bundles whose digests are right and whose proof is not that of this build.
        let bundle = |name: &str, edit: &dyn Fn(&Path)| {
            first.ok(&["evidence", "tariff", "--out", name, "--proof", "saved"]);
            edit(&first.path(name).join("proof"));
            reseal(&first.path(name));
        };
        bundle("bundle", &|_| {});
        bundle("stale", &|proof| {
            let mut head = common::read_json(&proof.join("proof.json"));
            head["runtime_bytes_sha256"] = "0".repeat(64).into();
            common::write_json(&proof.join("proof.json"), &head);
        });
        bundle("missing", &|proof| fs::remove_file(proof.join("Call0.part")).unwrap());
        // Each file is a valid certificate, but for another part of the calls.
        bundle("rejected", &|proof| {
            fs::copy(proof.join("Call1.part"), proof.join("Call0.part")).unwrap();
        });

        std::thread::scope(|s| {
            s.spawn(|| substitute_deployment("optimized", &required, is("pass", "")));
            s.spawn(|| {
                assert_eq!(lean(&first, "bundle"), (is("pass", ""), json!("replayed")));
                assert_eq!(lean(&first, "stale").0, is("fail", "PROOF_RUNTIME"));
                assert_eq!(lean(&first, "missing").0, is("fail", "PROOF_MISSING"));
                assert_eq!(lean(&first, "rejected").0, is("fail", "PROOF_REJECTED"));
            });
            // The second Tariff's build is consistent, and does not do what the specification says.
            s.spawn(|| assert_eq!(lean(&second, "out/tariff"), (is("fail", "PROOF_DIFFERS"), json!("searched"))));
        });
    }

    #[test]
    #[ignore = "needs pinned Rattle, Bazel and solc (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn the_items_of_a_program_are_proved_again() {
        let bazel = common::repo(".toolchain/bin/bazel");
        for tool in [&common::repo("vendor/rattle/rattle/build/rattle"), &bazel] {
            assert!(tool.is_file(), "missing {}; run `scripts/setup-toolchain.sh --rattle`, {SKIP}", tool.display());
        }
        let mut ws = Workspace::new();
        ws.solc = common::tools().0;
        let dir = proved_batch(&ws);
        let (bazel, module) = (bazel.to_str().unwrap().to_owned(), common::repo("rattle"));
        let verify = |evidence: &str| {
            let tools = ["--skip-lean", "--bazel", &bazel, "--module", module.to_str().unwrap()];
            verify_report(&ws, &[&["verify", "rattle/examples/batch", "--evidence", evidence], &tools[..]].concat())
        };
        let report = verify("out/batch");
        for claim in [&RATTLE_CLAIMS[..], &["artifact_integrity", "artifact_reproduction"]].concat() {
            assert_eq!(outcome(&report, claim), is("pass", ""), "{claim}: {report:#}");
        }
        // A record of another guard proof, in a manifest that is otherwise consistent.
        copy_flat(&dir, &ws.path("guard"));
        let mut m = common::manifest(&dir);
        m["proof"]["guard"]["sha256"] = "0".repeat(64).into();
        common::write_manifest(&ws.path("guard"), &m);
        let report = verify("guard");
        assert_eq!(outcome(&report, "guard_proof"), is("fail", "GUARD_MISMATCH"));
        assert_eq!(report["failed_claims"], json!(["guard_proof"]));
        // An edited proof file of the shared crate makes the record stale.
        ws.edit("rattle/examples/batch_lib/ledger.barchan", "\n", "\n\n");
        let report = verify("out/batch");
        assert_eq!(outcome(&report, "source_proof"), is("fail", "STALE_SOURCES"));
        assert_eq!(outcome(&report, "artifact_reproduction"), is("fail", "STALE_SOURCES"));
    }
}

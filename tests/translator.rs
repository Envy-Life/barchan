mod common;

use std::path::Path;

use serde_json::json;

use barchan::artifacts;
use barchan::codegen::abi::Abi;
use barchan::guard::{guard_crate, parse_table, table_crate};
use barchan::mir::analysis::{Domain, Model, Shape, domain};
use barchan::mir::export::{self, CompilerHash};
use barchan::mir::interp::interpret;
use barchan::mir::ir::item_id;
use barchan::mir::validate::validate;
use barchan::oracle::Oracle;
use barchan::tools::solc::Profile;
use common::{fake_solc, fixture, generate, load, manifest, publish, publish_with, text, write_manifest};

#[test]
fn selector_matches_the_rfc() {
    let abi = Abi::of(&load("counter")).unwrap();
    assert_eq!(abi.functions[0].signature(), "increment(uint8)");
    assert_eq!(abi.functions[0].selector_hex(), "0xd6b46330");
}

#[test]
fn counter_yul_has_the_reference_guards() {
    let text = generate(&load("counter"));
    for needle in [
        "object \"Counter\"",
        "if callvalue() { revert(0, 0) }",
        "switch shr(224, calldataload(0))",
        "case 0xd6b46330 {",
        "if iszero(eq(calldatasize(), 36)) { revert(0, 0) }",
        "if gt(a_0, 255) { revert(0, 0) }",
        "mstore(0, fn_increment(a_0))",
        "return(0, 32)",
        "default { revert(0, 0) }",
        "function fn_increment(p_0) -> r {",
        "if gt(p_0, 254) { revert(0, 0) }",
        "let t_1 := add(p_0, 1)",
    ] {
        assert!(text.contains(needle), "missing `{needle}` in\n{text}");
    }
}

#[test]
fn the_guard_follows_the_constant() {
    let e = load("add_two");
    let text = generate(&e);
    assert!(text.contains("if gt(p_0, 253) { revert(0, 0) }"), "{text}");
    let f = &e.functions[0];
    assert_eq!(interpret(f, &[41]), Some(43));
    assert_eq!(interpret(f, &[253]), Some(255));
    assert_eq!(interpret(f, &[254]), None);
}

#[test]
fn every_function_gets_an_entry_and_a_guard() {
    let e = load("steps");
    let abi = Abi::of(&e).unwrap();
    let sigs: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
    assert_eq!(sigs, ["step_one(uint8)", "step_three(uint8)"]);
    let text = generate(&e);
    for f in &abi.functions {
        assert!(text.contains(&format!("case {} {{", f.selector_hex())), "{text}");
    }
    assert!(text.contains("function fn_step_one(p_0) -> r {") && text.contains("function fn_step_three(p_0) -> r {"));
    assert!(text.contains("if gt(p_0, 254) { revert(0, 0) }") && text.contains("if gt(p_0, 252) { revert(0, 0) }"));
}

#[test]
fn functions_that_would_share_an_abi_name_are_rejected() {
    let steps = text("steps");
    let clash = steps.replace("steps::step_one", "steps::a::f").replace("steps::step_three", "steps::b::f");
    let fix = |t: &str, path: &[&str]| {
        let wrong = t.lines().find(|l| l.ends_with(&path.join("::"))).unwrap().to_owned();
        t.replace(&wrong, &format!("function {} {}", item_id(path), path.join("::")))
    };
    let clash = fix(&fix(&clash, &["steps", "a", "f"]), &["steps", "b", "f"]);
    let err = Abi::of(&export::parse(&clash).unwrap()).unwrap_err().to_string();
    assert!(err.contains("steps::a::f") && err.contains("steps::b::f") && err.contains("`f`"), "{err}");
}

#[test]
fn unsupported_inputs_are_rejected_by_name() {
    let err = validate(&load("wrapping").functions[0]).unwrap_err().to_string();
    assert!(err.contains("counter::increment") && err.contains("wrapping"), "{err}");
    let err = validate(&load("call").functions[0]).unwrap_err().to_string();
    assert!(err.contains("statement Call"), "{err}");
}

#[test]
fn item_ids_follow_rattle() {
    let e = load("counter");
    assert_eq!(e.functions[0].item_id, item_id(&["counter", "increment"]));
    assert_ne!(item_id(&["counter", "increment"]), item_id(&["counterincrement"]));
}

#[test]
fn corrupt_and_mismatched_exports_are_rejected() {
    let good = text("counter");
    let traversal = good
        .replace("crate counter", "crate ..")
        .replace("//examples/counter:counter", "//examples/counter:..")
        .replace(
            "13497052439866936802 counter::increment",
            &format!("{} ..::increment", item_id(&["..", "increment"])),
        );
    let cases = [
        ("empty", String::new()),
        ("no final newline", good.trim_end().to_owned()),
        ("schema", good.replace("barchan-mir 2", "barchan-mir 1")),
        ("adapter", good.replace("barchan-export 0.2.0", "barchan-export 9.9.9")),
        ("compiler hash", good.replace("compiler 0000000000000000", "compiler 00")),
        ("item id", good.replace("function 13497052439866936802", "function 13497052439866936803")),
        ("foreign crate", good.replace("counter::increment", "other::increment")),
        ("crate name that is a path", traversal),
        ("target of another crate", good.replace("//examples/counter:counter", "//examples/counter:other")),
        (
            "target outside the main repository",
            good.replace("//examples/counter:counter", "@x//examples/counter:counter"),
        ),
        ("target with a parent segment", good.replace("//examples/counter:counter", "//examples/../counter:counter")),
        ("no functions", good.replace("functions 1", "functions 0")),
        ("fewer functions than declared", good.replace("functions 1", "functions 2")),
        ("huge local count", good.replace("locals 3", "locals 18446744073709551615")),
        ("leading zero", good.replace("const u8 1", "const u8 01")),
        ("extra token", good.replace("return copy 2", "return copy 2 x")),
        ("op order", good.replace("op 1 ", "op 7 ")),
        ("op count", good.replace("ops 3", "ops 4")),
        ("unknown op", good.replace("op 1 assign 2 operand copy 1", "op 1 frobnicate")),
        ("unknown binary operator", good.replace("binary add strict", "binary frob strict")),
        ("add without a mode", good.replace("binary add strict", "binary add -")),
        ("comparison with a mode", good.replace("binary add strict", "binary eq strict")),
        ("param kind", good.replace("local 0 param u8", "local 0 var u8")),
        ("param type", good.replace("local 0 param u8", "local 0 param u16")),
        ("double space", good.replace("result u8", "result  u8")),
        ("trailing data", format!("{good}end\n")),
        ("crlf", good.replace('\n', "\r\n")),
    ];
    for (what, text) in cases {
        assert!(export::parse(&text).is_err(), "{what} was accepted");
    }
    let one = item_id(&["steps", "step_one"]).to_string();
    let three = item_id(&["steps", "step_three"]).to_string();
    let twice = text("steps").replace("step_three", "step_one").replace(&three, &one);
    let err = format!("{:#}", export::parse(&twice).unwrap_err());
    assert!(err.contains("exported twice"), "{err}");
}

/// RFC 0028: an export from before the rename names the migration guide, for both the header and the adapter.
#[test]
fn a_pre_rename_export_points_to_the_migration_guide() {
    let good = text("counter");
    let header = format!("{:#}", export::parse(&good.replace("barchan-mir", "rattle-evm-mir")).unwrap_err());
    assert!(
        header.contains("predates the Barchan rename") && header.contains("docs/migrating-to-barchan.md"),
        "{header}"
    );
    let adapter = format!("{:#}", export::parse(&good.replace("barchan-export", "rattle-evm-export")).unwrap_err());
    assert!(adapter.contains("predates the Barchan rename"), "{adapter}");
}

#[test]
fn outside_the_subset_is_rejected_after_parsing() {
    let good = text("counter");
    let cases = [
        ("u16", good.replace("result u8", "result u16"), "returns u16"),
        ("sub", good.replace("binary add strict", "binary sub strict"), "binary operator `sub`"),
        ("comparison", good.replace("binary add strict", "binary lt -"), "binary operator `lt`"),
        ("saturating", good.replace("add strict", "add saturating"), "saturating"),
        ("generic", good.replace("generics 0 0", "generics 1 0"), "generic"),
        ("coroutine", good.replace("entry start", "entry resume"), "coroutine"),
        ("cast", good.replace("op 1 assign 2 operand copy 1", "op 1 assign 2 unsupported Cast"), "rvalue Cast"),
        (
            "use before assign",
            good.replace("op 1 assign 2 operand copy 1", "op 1 assign 2 operand copy 2"),
            "read before",
        ),
        ("big constant", good.replace("const u8 1", "const u8 256"), "does not fit"),
        ("constant of another type", good.replace("const u8 1", "const u16 1"), "constant's type"),
        ("two locals", good.replace("copy 0 const u8 1", "copy 0 copy 0"), "a local and a constant"),
    ];
    for (what, text, needle) in cases {
        let e = export::parse(&text).unwrap_or_else(|err| panic!("{what}: {err:#}"));
        let err = validate(&e.functions[0]).expect_err(what).to_string();
        assert!(err.contains(needle) && err.starts_with("counter::increment"), "{what}: {err}");
    }
}

/// The analysis that sets each guard's bound agrees with the interpreter on every input.
#[test]
fn the_domain_analysis_matches_the_interpreter() {
    for name in ["counter", "add_two", "steps", "real-counter"] {
        for f in &load(name).functions {
            validate(f).unwrap();
            let d = domain(f).unwrap();
            for x in 0..=255u128 {
                let want = (x <= d.max_input).then(|| x + d.offset);
                assert_eq!(interpret(f, &[x]), want, "{}({x})", f.qualified_name());
            }
        }
    }
    assert_eq!(domain(&load("add_two").functions[0]).unwrap(), Domain { max_input: 253, offset: 2 });
}

/// A function returning a constant is valid MIR, but the guard proof can't state its result. This used to
/// panic on a subtraction overflow; it must be a diagnostic.
#[test]
fn a_constant_result_is_a_diagnostic() {
    let constant = text("counter").replace("op 2 return copy 2", "op 2 return const u8 5");
    let f = &export::parse(&constant).unwrap().functions[0];
    validate(f).unwrap();
    let err = domain(f).unwrap_err().to_string();
    assert!(err.contains("counter::increment") && err.contains("returns a constant"), "{err}");
}

#[test]
fn generated_crates_follow_the_arithmetic() {
    let e = load("steps");
    let shapes: Vec<Shape> = e.functions.iter().map(|f| Shape::Offset(domain(f).unwrap())).collect();
    let models: Vec<Model> = shapes.iter().copied().map(Model::Shape).collect();
    let g = guard_crate(&e, &models);
    assert_eq!(g.name, "steps_evm_guard");
    let lib = &g.files.iter().find(|(p, _)| *p == "src/lib.rt").unwrap().1;
    for needle in [
        "pub fn admitted_step_one(x: u8) -> u8",
        "requires { x ≤ 254 }",
        "ensures { result ≡ x + 1 }",
        "steps::step_one(x)",
        "pub fn admitted_step_three(x: u8) -> u8",
        "requires { x ≤ 252 }",
        "ensures { result ≡ x + 3 }",
    ] {
        assert!(lib.contains(needle), "missing `{needle}` in\n{lib}");
    }
    let build = &g.files.iter().find(|(p, _)| *p == "BUILD.bazel").unwrap().1;
    assert!(build.contains("deps = [\"//examples/steps:steps\"]"), "{build}");
    let t = table_crate(&e, &shapes);
    let main = &t.files.iter().find(|(p, _)| *p == "src/main.rt").unwrap().1;
    assert!(
        main.contains("println!(\"step_three {} {}\", x1, steps::step_three(x1));") && main.contains("if x1 == 252")
    );
}

#[test]
fn host_tables_are_read_strictly() {
    let expected = [("f", 2), ("g", 0)];
    let good = "f 0 1\nf 1 2\nf 2 3\ng 0 9\n";
    assert_eq!(parse_table(good, &expected).unwrap(), vec![vec![1, 2, 3], vec![9]]);
    let cases = [
        ("skipped input", "f 0 1\nf 2 3\ng 0 9\n"),
        ("too short", "f 0 1\nf 1 2\nf 2 3\n"),
        ("trailing line", "f 0 1\nf 1 2\nf 2 3\ng 0 9\ng 1 9\n"),
        ("bad value", "f 0 1\nf 1 x\nf 2 3\ng 0 9\n"),
        ("signed value", "f 0 1\nf 1 +2\nf 2 3\ng 0 9\n"),
        ("wrong function", "f 0 1\nf 1 2\nf 2 3\nh 0 9\n"),
        ("extra field", "f 0 1\nf 1 2 2\nf 2 3\ng 0 9\n"),
    ];
    for (what, text) in cases {
        assert!(parse_table(text, &expected).is_err(), "{what} was accepted");
    }
}

#[test]
fn oracles_are_read_strictly() {
    let o = Oracle::parse("increment add 1\nadd_two add 2\n").unwrap();
    assert_eq!(o.eval("increment", 255, 254), Some(255));
    assert_eq!(o.eval("increment", 255, 255), None);
    assert_eq!(o.eval("add_two", 255, 41), Some(43));
    assert_eq!(o.eval("other", 255, 1), None);
    for bad in ["", "add 1", "increment add", "increment sub 1", "increment add 01", "f add 1\nf add 2"] {
        assert!(Oracle::parse(bad).is_err(), "`{bad}` was accepted");
    }
}

fn artifact_files(tag: &str, status: &str) -> Vec<(String, Vec<u8>)> {
    let manifest = json!({ "schema": artifacts::SCHEMA_2, "proof": { "status": status }, "tag": tag });
    vec![("build.json".into(), manifest.to_string().into_bytes()), ("runtime.hex".into(), tag.as_bytes().to_vec())]
}

fn published_tag(dir: &Path) -> String {
    std::fs::read_to_string(dir.join("runtime.hex")).unwrap()
}

/// Publication replaces artifacts atomically and refuses what it must not overwrite.
#[test]
fn publication_replaces_only_artifacts() {
    let out = tempfile::tempdir().unwrap();
    let dir = out.path().join("counter");
    artifacts::publish(&dir, &artifact_files("one", "unchecked"), artifacts::Proved::Nothing).unwrap();
    assert_eq!(published_tag(&dir), "one");
    artifacts::publish(&dir, &artifact_files("two", "proved"), artifacts::Proved::Contract).unwrap();
    assert_eq!(published_tag(&dir), "two");

    let err = artifacts::publish(&dir, &artifact_files("three", "unchecked"), artifacts::Proved::Nothing).unwrap_err();
    assert!(format!("{err:#}").contains("refusing to replace it with unchecked output"), "{err:#}");
    assert_eq!(published_tag(&dir), "two");

    let other = out.path().join("notes");
    std::fs::create_dir(&other).unwrap();
    std::fs::write(other.join("keep.txt"), "mine").unwrap();
    let err = artifacts::publish(&other, &artifact_files("x", "proved"), artifacts::Proved::Contract).unwrap_err();
    assert!(format!("{err:#}").contains("not a barchan artifact directory"), "{err:#}");
    assert_eq!(std::fs::read_to_string(other.join("keep.txt")).unwrap(), "mine");

    let mut left: Vec<String> =
        std::fs::read_dir(out.path()).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
    left.sort();
    assert_eq!(left, [".counter.lock", ".notes.lock", "counter", "notes"], "no staging or old directory is left");
}

/// A failed build leaves the previous artifacts untouched and no staging directory behind.
#[test]
fn failed_builds_publish_nothing() {
    let out = tempfile::tempdir().unwrap();
    let try_build = |name: &str, solc: &Path| {
        let bytes = text(name).into_bytes();
        let export = export::parse(std::str::from_utf8(&bytes).unwrap()).unwrap();
        artifacts::build(
            &artifacts::Options {
                export: &export,
                export_bytes: &bytes,
                out_root: out.path(),
                solc,
                profile: Profile::Default,
                proof: json!({ "status": "unchecked" }),
                inputs: vec![],
            },
            None,
        )
        .map(|_| ())
    };
    let missing_solc = Path::new("/nonexistent/solc");
    assert!(try_build("counter", missing_solc).is_err());
    assert!(try_build("wrapping", missing_solc).is_err());
    let left: Vec<_> = std::fs::read_dir(out.path()).unwrap().collect();
    assert!(left.is_empty(), "left behind {left:?}");
}

/// Every file under `root`, by path relative to it, with its bytes. Dot files (locks) are included.
fn tree(root: &Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    let mut files = std::collections::BTreeMap::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                let rel = path.strip_prefix(root).unwrap().to_string_lossy().into_owned();
                files.insert(rel, std::fs::read(&path).unwrap());
            }
        }
    }
    files
}

/// Threads that write and run scripts at once never find one busy, though each starts processes while others write.
#[test]
fn a_fake_solc_runs_while_other_threads_start_processes() {
    let tmp = tempfile::tempdir().unwrap();
    std::thread::scope(|s| {
        for thread in 0..16 {
            let dir = tmp.path().join(thread.to_string());
            std::fs::create_dir(&dir).unwrap();
            s.spawn(move || {
                for round in 0..50 {
                    let run = std::process::Command::new(fake_solc(&dir)).arg("--version").output();
                    assert!(run.unwrap_or_else(|e| panic!("round {round}: {e}")).status.success());
                }
            });
        }
    });
}

/// A rebuild that fails leaves the artifacts already published byte for byte as they were, through the
/// library and the CLI, for a pure and a wrapped directory. Each rebuild would change the output: it uses a
/// different export of the same crate.
#[test]
fn a_failed_rebuild_keeps_the_previous_artifacts() {
    const CONFIG: &str = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0}"#;
    let tmp = tempfile::tempdir().unwrap();
    let good_solc = fake_solc(tmp.path());
    let failing_solc = tmp.path().join("failing-solc");
    common::write_executable(
        &failing_solc,
        "#!/bin/sh\n[ \"$1\" = --version ] && { echo \"Version: 0.8.30+commit.73712a01.Linux.g++\"; exit; }\ncat >/dev/null\necho '{\"errors\":[{\"severity\":\"error\",\"formattedMessage\":\"injected failure\"}]}'\n",
    );
    let missing_solc = tmp.path().join("missing-solc");

    for config in [None, Some(CONFIG)] {
        let out = tmp.path().join(if config.is_some() { "wrapped" } else { "pure" });
        publish(&out, &good_solc, "real-counter", config);
        let before = tree(&out);
        assert!(before.contains_key("counter/build.json"), "{:?}", before.keys());

        for (solc, needle) in [(&missing_solc, "missing-solc"), (&failing_solc, "injected failure")] {
            let bytes = text("counter").into_bytes();
            let export = export::parse(std::str::from_utf8(&bytes).unwrap()).unwrap();
            let opts = artifacts::Options {
                export: &export,
                export_bytes: &bytes,
                out_root: &out,
                solc,
                profile: Profile::Default,
                proof: json!({ "status": "unchecked" }),
                inputs: vec![],
            };
            let file = config.map(|c| barchan::wrapper::WrapperFile::from_json(c.into()).unwrap());
            let err = artifacts::build(&opts, file.as_ref()).err().expect("the rebuild fails");
            assert!(format!("{err:#}").contains(needle), "{err:#}");
            assert!(tree(&out) == before, "{} changed the artifacts after: {err:#}", solc.display());
        }

        if config.is_none() {
            let fixture = common::fixture("counter.txt");
            let run = std::process::Command::new(env!("CARGO_BIN_EXE_barchan"))
                .arg("translate")
                .arg(&fixture)
                .arg("--out")
                .arg(&out)
                .arg("--solc")
                .arg(&missing_solc)
                .env_remove("BARCHAN_SOLC")
                .output()
                .unwrap();
            assert!(!run.status.success(), "translate succeeded without solc");
            assert!(tree(&out) == before, "a failed `translate` changed the artifacts");
        }
        // The control: the same rebuild with a working solc does replace them.
        publish(&out, &good_solc, "counter", config);
        assert!(tree(&out) != before, "the rebuild would not have changed the artifacts");
    }
}

#[test]
fn edited_artifacts_fail_verification() {
    let out = tempfile::tempdir().unwrap();
    let dir = out.path().join("counter");
    let runtime = b"0x00\n".to_vec();
    let manifest = json!({
        "schema": artifacts::SCHEMA_2,
        "outputs": { "runtime.hex": { "sha256": artifacts::sha256_hex(&runtime) } },
    });
    let files = vec![("runtime.hex".to_owned(), runtime), ("build.json".to_owned(), manifest.to_string().into_bytes())];
    artifacts::publish(&dir, &files, artifacts::Proved::Nothing).unwrap();
    artifacts::read_verified(&dir).unwrap();
    std::fs::write(dir.join("runtime.hex"), "0x01\n").unwrap();
    let err = format!("{:#}", artifacts::read_verified(&dir).unwrap_err());
    assert!(err.contains("runtime.hex"), "{err}");
}

/// A checked build refuses an export from any compiler but the pinned one, and a pin that is missing or is
/// not a compiler hash.
#[test]
fn the_compiler_pin_admits_only_its_compiler() {
    let e = load("real-counter");
    let dir = tempfile::tempdir().unwrap();
    let pin_path = dir.path().join("COMPILER_HASH");
    let pin = |text: &str| {
        std::fs::write(&pin_path, text).unwrap();
        CompilerHash::read_pin(&pin_path)
    };
    e.require_compiler(&pin("178810e5606b0129\n").unwrap(), &pin_path).unwrap();
    let err = e.require_compiler(&pin("0123456789abcdef").unwrap(), &pin_path).unwrap_err().to_string();
    assert!(
        err.contains("read by compiler 178810e5606b0129") && err.contains("pins compiler 0123456789abcdef"),
        "{err}"
    );
    let err = format!("{:#}", pin("0123456789ABCDEF").unwrap_err());
    assert!(err.contains("is not a compiler pin") && err.contains("16 lowercase hex digits"), "{err}");
    let err = format!("{:#}", CompilerHash::read_pin(&dir.path().join("missing")).unwrap_err());
    assert!(err.contains("could not read the compiler pin"), "{err}");
}

/// A real export of rattle/examples/counter from the pinned compiler (compiler hash 178810e5606b0129).
#[test]
fn a_real_export_translates() {
    let e = load("real-counter");
    assert_eq!(e.compiler.to_string(), "178810e5606b0129");
    assert_eq!(e.target, "//examples/counter:counter");
    let f = &e.functions[0];
    validate(f).unwrap();
    assert_eq!(interpret(f, &[41]), Some(42));
    assert_eq!(interpret(f, &[255]), None);
    let text = generate(&e);
    assert!(text.contains("if gt(p_0, 254) { revert(0, 0) }") && text.contains("let t_1 := add(p_0, 1)"), "{text}");
    // A scratch local that an operation uses must still be a u8.
    let bad = self::text("real-counter").replace("op 0 assign 1 binary", "op 0 assign 4 binary");
    let err = validate(&export::parse(&bad).unwrap().functions[0]).unwrap_err().to_string();
    assert!(err.contains("usize"), "{err}");
}

/// RFC 0025: CLI `--profile` accepts omitted (default), `default`, and `optimized`, and rejects unknown values.
#[test]
fn cli_profile_flag_boundaries() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());
    let mir = fixture("real-counter.txt");

    for (tag, args, expected) in [
        ("omitted", vec![], Profile::Default),
        ("default", vec!["--profile", "default"], Profile::Default),
        ("optimized", vec!["--profile", "optimized"], Profile::Optimized),
    ] {
        let out = tmp.path().join(tag);
        let run = std::process::Command::new(env!("CARGO_BIN_EXE_barchan"))
            .arg("translate")
            .arg(&mir)
            .arg("--out")
            .arg(&out)
            .arg("--solc")
            .arg(&solc)
            .args(&args)
            .env_remove("BARCHAN_SOLC")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(run.status.success(), "{tag}: {}", String::from_utf8_lossy(&run.stderr));
        assert!(stdout.contains(&format!("profile:      {} ", expected.name())), "{tag}: {stdout}");
        let m = manifest(&out.join("counter"));
        assert_eq!(m["evm"], artifacts::evm(expected), "{tag}");
        assert_eq!(artifacts::profile_of(&m).unwrap(), expected, "{tag}");
    }

    let bogus_out = tmp.path().join("bogus");
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_barchan"))
        .arg("translate")
        .arg(&mir)
        .arg("--out")
        .arg(&bogus_out)
        .arg("--solc")
        .arg(&solc)
        .args(["--profile", "bogus"])
        .env_remove("BARCHAN_SOLC")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(!run.status.success(), "bogus profile must fail");
    assert!(stderr.contains("bogus") && stderr.contains("default") && stderr.contains("optimized"), "{stderr}");
    assert!(!bogus_out.exists(), "rejected --profile must not create output");
}

/// `artifacts::published` checks file-set completeness, `<crate>.yul`, and `abi.json` for `SCHEMA_2` builds
/// too, even when `build.json` digests have been updated to match the tampered files.
#[test]
fn schema_2_published_rejects_tampered_files_and_file_set() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());

    let fresh = |tag: &str| {
        let dir = publish(&tmp.path().join(tag), &solc, "real-counter", None);
        assert_eq!(manifest(&dir)["schema"], artifacts::SCHEMA_2);
        dir
    };

    // A build from before the Barchan rename names the migration guide.
    let legacy = fresh("legacy");
    let mut m = manifest(&legacy);
    m["schema"] = "rattle-evm.build/2".into();
    write_manifest(&legacy, &m);
    let err = format!("{:#}", artifacts::published(&legacy).err().expect("legacy schema"));
    assert!(err.contains("docs/migrating-to-barchan.md"), "{err}");

    // Another build published to the directory after this one was loaded: intact, but not the build under test.
    let replaced = fresh("replaced");
    let loaded = artifacts::published(&replaced).unwrap();
    loaded.check_current().unwrap();
    let mut m = manifest(&replaced);
    m["proof"]["note"] = "another build".into();
    write_manifest(&replaced, &m);
    let err = format!("{:#}", loaded.check_current().unwrap_err());
    assert!(err.contains("another build replaced"), "{err}");

    // Missing file (dropped from both disk and build.json outputs).
    let missing = fresh("missing");
    std::fs::remove_file(missing.join("abi.json")).unwrap();
    let mut m = manifest(&missing);
    m["outputs"].as_object_mut().unwrap().remove("abi.json");
    write_manifest(&missing, &m);
    let err = format!("{:#}", artifacts::published(&missing).err().expect("missing abi.json"));
    assert!(err.contains("expected exactly the outputs"), "{err}");

    // Extra file in directory.
    let extra = fresh("extra");
    std::fs::write(extra.join("extra.txt"), "stray").unwrap();
    let err = format!("{:#}", artifacts::published(&extra).err().expect("extra file"));
    assert!(err.contains("expected exactly the outputs"), "{err}");

    // Edited <crate>.yul with refreshed digest.
    let edited_yul = fresh("edited-yul");
    let yul_bytes = b"object \"Counter\" { code {} }\n";
    std::fs::write(edited_yul.join("counter.yul"), yul_bytes).unwrap();
    let mut m = manifest(&edited_yul);
    m["outputs"]["counter.yul"] = json!({ "sha256": artifacts::sha256_hex(yul_bytes) });
    write_manifest(&edited_yul, &m);
    let err = format!("{:#}", artifacts::published(&edited_yul).err().expect("edited yul"));
    assert!(err.contains("counter.yul is not what the translator generates"), "{err}");

    // Edited abi.json with refreshed digest.
    let edited_abi = fresh("edited-abi");
    let abi_bytes = b"[]\n";
    std::fs::write(edited_abi.join("abi.json"), abi_bytes).unwrap();
    let mut m = manifest(&edited_abi);
    m["outputs"]["abi.json"] = json!({ "sha256": artifacts::sha256_hex(abi_bytes) });
    write_manifest(&edited_abi, &m);
    let err = format!("{:#}", artifacts::published(&edited_abi).err().expect("edited abi"));
    assert!(err.contains("abi.json differs from the endpoints"), "{err}");
}

/// `artifacts::check_reproduced` accepts fresh builds, rejects edited `runtime.hex` even with refreshed
/// digests, and rejects manifests claiming a different `tools.solc` version.
#[test]
fn check_reproduced_verifies_bytecode_and_solc_version() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());

    for profile in Profile::ALL {
        let dir = publish_with(&tmp.path().join(profile.name()), &solc, "real-counter", None, profile);
        assert_eq!(artifacts::check_reproduced(&dir, &solc).unwrap(), profile);
    }

    // Edited runtime.hex with refreshed digest in build.json.
    let edited = publish(&tmp.path().join("edited-runtime"), &solc, "real-counter", None);
    let bogus_runtime = b"0xfe\n";
    std::fs::write(edited.join("runtime.hex"), bogus_runtime).unwrap();
    let mut m = manifest(&edited);
    m["outputs"]["runtime.hex"] = json!({ "sha256": artifacts::sha256_hex(bogus_runtime) });
    write_manifest(&edited, &m);
    let err = format!("{:#}", artifacts::check_reproduced(&edited, &solc).unwrap_err());
    assert!(err.contains("does not reproduce creation.hex and runtime.hex"), "{err}");

    // Wrong tools.solc in build.json.
    let wrong_solc = publish(&tmp.path().join("wrong-solc"), &solc, "real-counter", None);
    let mut m = manifest(&wrong_solc);
    m["tools"]["solc"] = json!("0.8.29");
    write_manifest(&wrong_solc, &m);
    let err = format!("{:#}", artifacts::check_reproduced(&wrong_solc, &solc).unwrap_err());
    assert!(err.contains("built with solc 0.8.29, requires"), "{err}");
}

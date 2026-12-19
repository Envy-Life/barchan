use rattle_evm::abi::Abi;
use rattle_evm::ir::interpret;
use rattle_evm::{artifacts, export, validate, yul};
use serde_json::json;
use std::path::{Path, PathBuf};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(format!("{name}.txt"))
}

fn load(name: &str) -> export::Export {
    export::parse(&std::fs::read_to_string(fixture(name)).unwrap()).unwrap()
}

#[test]
fn selector_matches_the_rfc() {
    let e = load("counter");
    let abi = Abi::of(&e.function);
    assert_eq!(abi.signature(), "increment(uint8)");
    assert_eq!(abi.selector_hex(), "0xd6b46330");
}

#[test]
fn counter_yul_has_the_reference_guards() {
    let e = load("counter");
    validate::validate(&e.function).unwrap();
    let text = yul::generate(&e.function, &Abi::of(&e.function));
    for needle in [
        "object \"Counter\"",
        "if callvalue() { revert(0, 0) }",
        "if iszero(eq(calldatasize(), 36)) { revert(0, 0) }",
        "if iszero(eq(shr(224, calldataload(0)), 0xd6b46330)) { revert(0, 0) }",
        "if gt(p_0, 255) { revert(0, 0) }",
        "if gt(p_0, 254) { revert(0, 0) }",
        "let t_1 := add(p_0, 1)",
        "return(0, 32)",
    ] {
        assert!(text.contains(needle), "missing `{needle}` in\n{text}");
    }
}

#[test]
fn the_guard_follows_the_constant() {
    let e = load("add_two");
    let text = yul::generate(&e.function, &Abi::of(&e.function));
    assert!(text.contains("if gt(p_0, 253) { revert(0, 0) }"), "{text}");
    assert_eq!(interpret(&e.function, &[41]), Some(43));
    assert_eq!(interpret(&e.function, &[253]), Some(255));
    assert_eq!(interpret(&e.function, &[254]), None);
}

#[test]
fn unsupported_inputs_are_rejected_by_name() {
    let err = validate::validate(&load("wrapping").function).unwrap_err().to_string();
    assert!(err.contains("counter::increment") && err.contains("wrapping"), "{err}");
    let err = validate::validate(&load("call").function).unwrap_err().to_string();
    assert!(err.contains("statement Call"), "{err}");
}

#[test]
fn item_ids_follow_rattle() {
    let e = load("counter");
    assert_eq!(e.function.item_id, rattle_evm::ir::item_id(&["counter", "increment"]));
    assert_ne!(rattle_evm::ir::item_id(&["counter", "increment"]), rattle_evm::ir::item_id(&["counterincrement"]));
}

#[test]
fn corrupt_and_mismatched_exports_are_rejected() {
    let good = std::fs::read_to_string(fixture("counter")).unwrap();
    let cases = [
        ("empty", String::new()),
        ("no final newline", good.trim_end().to_owned()),
        ("schema", good.replace("rattle-evm-mir 1", "rattle-evm-mir 2")),
        ("adapter", good.replace("rattle-evm-export 0.1.0", "rattle-evm-export 9.9.9")),
        ("compiler hash", good.replace("compiler 0000000000000000", "compiler 00")),
        ("item id", good.replace("function 13497052439866936802", "function 13497052439866936803")),
        ("foreign crate", good.replace("counter::increment", "other::increment")),
        ("leading zero", good.replace("const u8 1", "const u8 01")),
        ("extra token", good.replace("return copy 2", "return copy 2 x")),
        ("op order", good.replace("op 1 ", "op 7 ")),
        ("op count", good.replace("ops 3", "ops 4")),
        ("unknown op", good.replace("op 1 assign 2 operand copy 1", "op 1 frobnicate")),
        ("param kind", good.replace("local 0 param u8", "local 0 var u8")),
        ("param type", good.replace("local 0 param u8", "local 0 param u16")),
        ("double space", good.replace("result u8", "result  u8")),
        ("trailing data", format!("{good}end\n")),
        ("crlf", good.replace('\n', "\r\n")),
    ];
    for (what, text) in cases {
        assert!(export::parse(&text).is_err(), "{what} was accepted");
    }
}

#[test]
fn outside_the_subset_is_rejected_after_parsing() {
    let good = std::fs::read_to_string(fixture("counter")).unwrap();
    let cases = [
        ("u16", good.replace("result u8", "result u16"), "returns u16"),
        ("sub", good.replace("binary add strict", "binary sub -"), "binary operator `sub`"),
        ("saturating", good.replace("add strict", "add saturating"), "saturating"),
        ("generic", good.replace("generics 0 0", "generics 1 0"), "generic"),
        ("coroutine", good.replace("entry start", "entry resume"), "coroutine"),
        ("cast", good.replace("op 1 assign 2 operand copy 1", "op 1 assign 2 unsupported Cast"), "rvalue Cast"),
        ("use before assign", good.replace("op 1 assign 2 operand copy 1", "op 1 assign 2 operand copy 2"), "read before"),
        ("big constant", good.replace("const u8 1", "const u8 256"), "does not fit"),
        ("two locals", good.replace("copy 0 const u8 1", "copy 0 copy 0"), "a local and a constant"),
    ];
    for (what, text, needle) in cases {
        let e = export::parse(&text).unwrap_or_else(|err| panic!("{what}: {err:#}"));
        let err = validate::validate(&e.function).expect_err(what).to_string();
        assert!(err.contains(needle) && err.starts_with("counter::increment"), "{what}: {err}");
    }
}

/// A failed build leaves the previous artifacts untouched and no staging directory behind.
#[test]
fn failed_builds_publish_nothing() {
    let out = tempfile::tempdir().unwrap();
    let opts = |mir: &Path, solc: &Path| {
        artifacts::build(&artifacts::Options {
            mir_export: mir,
            out_root: out.path(),
            solc,
            compiler_hash: None,
            proof: json!({ "status": "unchecked" }),
            extra_inputs: vec![],
        })
        .map(|_| ())
    };
    let missing_solc = Path::new("/nonexistent/solc");
    assert!(opts(&fixture("counter"), missing_solc).is_err());
    assert!(opts(&fixture("wrapping"), missing_solc).is_err());
    let left: Vec<_> = std::fs::read_dir(out.path()).unwrap().collect();
    assert!(left.is_empty(), "left behind {left:?}");
}

#[test]
fn guard_crates_follow_the_arithmetic() {
    use rattle_evm::guard::{Domain, domain, guard_crate};
    let e = load("add_two");
    let d = domain(&e.function).unwrap();
    assert_eq!(d, Domain { max_input: 253, offset: Some(2) });
    let g = guard_crate(&e.function, "examples/add_two", d);
    assert_eq!(g.name, "add_two_evm_guard");
    let lib = &g.files.iter().find(|(p, _)| *p == "src/lib.rt").unwrap().1;
    assert!(lib.contains("requires { x ≤ 253 }") && lib.contains("ensures { result ≡ x + 2 }"), "{lib}");
    assert!(lib.contains("add_two::increment(x)"), "{lib}");
    let build = &g.files.iter().find(|(p, _)| *p == "BUILD.bazel").unwrap().1;
    assert!(build.contains("\"//examples/add_two:add_two\""), "{build}");
}

#[test]
fn host_tables_are_read_strictly() {
    use rattle_evm::guard::parse_table;
    assert_eq!(parse_table("0 1\n1 2\n2 3\n", 2).unwrap(), vec![1, 2, 3]);
    assert!(parse_table("0 1\n2 3\n", 2).is_err(), "skipped input");
    assert!(parse_table("0 1\n1 2\n", 2).is_err(), "too short");
    assert!(parse_table("0 1\n1 x\n2 3\n", 2).is_err(), "bad value");
}

/// A real export of rattle/examples/counter from the pinned compiler (compiler hash 178810e5606b0129).
#[test]
fn a_real_export_translates() {
    let e = load("real-counter");
    assert_eq!(e.compiler, "178810e5606b0129");
    validate::validate(&e.function).unwrap();
    assert_eq!(interpret(&e.function, &[41]), Some(42));
    assert_eq!(interpret(&e.function, &[255]), None);
    let text = yul::generate(&e.function, &Abi::of(&e.function));
    assert!(text.contains("if gt(p_0, 254) { revert(0, 0) }") && text.contains("let t_1 := add(p_0, 1)"), "{text}");
    // A scratch local that an operation uses must still be a u8.
    let bad = std::fs::read_to_string(fixture("real-counter")).unwrap().replace("op 0 assign 1 binary", "op 0 assign 4 binary");
    let err = validate::validate(&export::parse(&bad).unwrap().function).unwrap_err().to_string();
    assert!(err.contains("usize"), "{err}");
}

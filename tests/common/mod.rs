//! Helpers shared by the integration tests: fixture loading, code generation, publication with a fake solc,
//! manifest edits and the pinned tools for the ignored Anvil runs.
//!
//! Each test crate uses a different subset, so unused helpers are expected.
#![allow(dead_code)]

pub mod mutants;
pub mod workspace;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::{Value, json};

use barchan::artifacts::{self, Options};
use barchan::codegen::{self, abi::Abi, yul};
use barchan::mir::export::{self, Export};
use barchan::mir::validate::validate;
use barchan::tools::solc::Profile;
use barchan::wrapper::{Source, Wrapper, WrapperFile};

/// The path of `<rel>` in the repository.
pub fn repo(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

/// The path of `tests/fixtures/<rel>`.
pub fn fixture(rel: &str) -> PathBuf {
    repo("tests/fixtures").join(rel)
}

/// The directory of `rattle/examples/<name>`.
pub fn example_dir(name: &str) -> PathBuf {
    repo("rattle/examples").join(name)
}

/// The text of `rattle/examples/<name>/<file>`.
pub fn example(name: &str, file: &str) -> String {
    let path = example_dir(name).join(file);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The text of `tests/fixtures/<name>.txt`; `name` may include a subdirectory.
pub fn text(name: &str) -> String {
    std::fs::read_to_string(fixture(&format!("{name}.txt"))).unwrap()
}

/// Asserts that `actual` equals the snapshot at `<rel>` in the repository, after rewriting the snapshot when
/// `BARCHAN_BLESS` is set. Bless only a deliberate, reviewed change.
pub fn snapshot(rel: &str, actual: &str) {
    let file = repo(rel);
    if std::env::var_os("BARCHAN_BLESS").is_some() {
        std::fs::write(&file, actual).unwrap();
    }
    let expected = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    assert!(expected == actual, "{rel} changed; if that is intended, rerun with BARCHAN_BLESS=1:\n{actual}");
}

/// The parsed fixture `name`.
pub fn load(name: &str) -> Export {
    export::parse(&text(name)).unwrap()
}

/// The `EVM.json` that `rattle/examples/<name>/CONTRACT` declares (RFC 0017), as `build` publishes it.
pub fn declared(name: &str) -> String {
    let dir = example_dir(name);
    let file = Wrapper::load(&dir).unwrap().expect("a CONTRACT");
    assert_eq!(file.source, Source::Declared, "{name} is declared in CONTRACT");
    String::from_utf8(file.bytes).unwrap()
}

/// Replaces every occurrence of `from` inside the Yul function `name`, which must hold exactly `count`. The
/// function's body ends at its first `leave`.
pub fn edit_fn(yul: &str, name: &str, from: &str, to: &str, count: usize) -> String {
    let start = yul.find(&format!("function {name}(")).unwrap_or_else(|| panic!("no {name}"));
    let end = start + yul[start..].find("leave").unwrap();
    let body = &yul[start..end];
    assert_eq!(body.matches(from).count(), count, "`{from}` in {name}");
    format!("{}{}{}", &yul[..start], body.replace(from, to), &yul[end..])
}

/// A wrapper configuration that must parse.
pub fn wrapper(config: &str) -> Wrapper {
    Wrapper::parse(config.as_bytes()).unwrap()
}

/// The pure contract's Yul, after validating every function.
pub fn generate(e: &Export) -> String {
    for f in &e.functions {
        validate(f).unwrap();
    }
    yul::generate(e, &Abi::of(e).unwrap())
}

/// A solc that prints fixed bytecode for the `Counter` object, so publication runs without the toolchain.
pub fn fake_solc(dir: &Path) -> PathBuf {
    let path = dir.join("solc");
    let evm = r#"{"evm":{"bytecode":{"object":"6000"},"deployedBytecode":{"object":"00"}}}"#;
    let script = format!(
        "#!/bin/sh\n[ \"$1\" = --version ] && {{ echo \"Version: 0.8.30+commit.73712a01.Linux.g++\"; exit; }}\ncat >/dev/null\necho '{{\"contracts\":{{\"counter.yul\":{{\"Counter\":{evm}}}}}}}'\n"
    );
    write_executable(&path, &script);
    path
}

/// Writes `script` to `path` as an executable.
pub fn write_executable(path: &Path, script: &str) {
    write_program(path, script.as_bytes());
}

/// Writes `program`, a script or a binary, to `path` as an executable. A child process does the writing: if
/// this one held the file open, a process that another test thread starts could inherit it, and running the program
/// would fail with "Text file busy".
pub fn write_program(path: &Path, program: &[u8]) {
    let mut sh = Command::new("sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    sh.stdin.take().unwrap().write_all(program).unwrap();
    assert!(sh.wait().unwrap().success(), "could not write {}", path.display());
}

/// Builds `fixture` into `<out>/<crate>/` under the default profile, wrapped by `config` if given, and returns
/// that directory.
pub fn publish(out: &Path, solc: &Path, fixture: &str, config: Option<&str>) -> PathBuf {
    publish_with(out, solc, fixture, config, Profile::Default)
}

/// Like `publish`, under the solc `profile`.
pub fn publish_with(out: &Path, solc: &Path, fixture: &str, config: Option<&str>, profile: Profile) -> PathBuf {
    let text = text(fixture);
    let export = export::parse(&text).unwrap();
    let opts = Options {
        export: &export,
        export_bytes: text.as_bytes(),
        out_root: out,
        solc,
        profile,
        proof: json!({ "status": "unchecked" }),
        inputs: vec![],
    };
    let file = config.map(|c| WrapperFile::from_json(c.as_bytes().to_vec()).unwrap());
    artifacts::build(&opts, file.as_ref()).unwrap().dir
}

/// The published `build.json` of `dir`.
pub fn manifest(dir: &Path) -> Value {
    read_json(&dir.join("build.json"))
}

/// Overwrites the published `build.json` of `dir`.
pub fn write_manifest(dir: &Path, manifest: &Value) {
    write_json(&dir.join("build.json"), manifest);
}

pub fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

pub fn write_json(path: &Path, value: &Value) {
    std::fs::write(path, serde_json::to_string_pretty(value).unwrap()).unwrap();
}

/// The pinned solc and Anvil from `BARCHAN_SOLC` and `BARCHAN_ANVIL`.
pub fn tools() -> (PathBuf, PathBuf) {
    let solc = PathBuf::from(std::env::var("BARCHAN_SOLC").expect("BARCHAN_SOLC"));
    let anvil = PathBuf::from(std::env::var("BARCHAN_ANVIL").expect("BARCHAN_ANVIL"));
    (solc, anvil)
}

/// Replaces the published bytecode with that of `yul` and records its digests, which replay accepts
/// because it does not recompile. The crate and object names and the solc profile come from the manifest.
pub fn swap_bytecode(dir: &Path, solc: &Path, yul: &str) {
    let mut m = manifest(dir);
    let contract = &m["contract"];
    let (file, object) = (format!("{}.yul", contract["crate"].as_str().unwrap()), contract["object"].as_str().unwrap());
    let profile = artifacts::profile_of(&m).unwrap();
    let compiled = barchan::tools::solc::compile(solc, &file, object, yul, profile).unwrap();
    for (name, code) in [("creation.hex", &compiled.creation), ("runtime.hex", &compiled.runtime)] {
        let text = format!("0x{}\n", hex::encode(code));
        std::fs::write(dir.join(name), &text).unwrap();
        m["outputs"][name] = json!({ "sha256": artifacts::sha256_hex(text.as_bytes()) });
    }
    write_manifest(dir, &m);
}

/// Claims in the manifest that the build in `dir` has the profile `claimed`, with that profile's Yul and its digest.
/// Only the bytecode still tells the truth, so that a reader has to recompile to find out.
pub fn relabel(dir: &Path, claimed: Profile) {
    let mut m = manifest(dir);
    m["evm"] = artifacts::evm(claimed);
    let name = format!("{}.yul", m["contract"]["crate"].as_str().unwrap());
    let export = export::parse(&std::fs::read_to_string(dir.join("mir.txt")).unwrap()).unwrap();
    let plan = Wrapper::load(dir).unwrap().map(|w| w.wrapper);
    let (_, yul) = codegen::contract(&export, plan.as_ref(), claimed).unwrap();
    m["outputs"][&name] = json!({ "sha256": artifacts::sha256_hex(yul.as_bytes()) });
    std::fs::write(dir.join(name), yul).unwrap();
    write_manifest(dir, &m);
}

/// Copies a project without a local build of it.
pub fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == ".barchan" || entry.file_name() == "out" {
            continue;
        }
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// Copies every regular file from `src` into `dst` (creating `dst` if needed).
pub fn copy_dir_flat(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap();
    for entry in std::fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file() {
            std::fs::copy(entry.path(), dst.join(entry.file_name())).unwrap();
        }
    }
}

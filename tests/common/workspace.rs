//! Programs built in a temporary directory through the CLI, with a fake solc and no Bazel, Rattle or Anvil.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

use barchan::artifacts::sha256_hex;
use barchan::lang::publish;
use barchan::tools::solc::Profile;

/// A directory for projects and builds, and a fake solc in it.
pub struct Workspace {
    pub dir: tempfile::TempDir,
    pub solc: PathBuf,
}

impl Workspace {
    pub fn new() -> Workspace {
        let dir = tempfile::tempdir().unwrap();
        let solc = fake_solc(dir.path());
        Workspace { dir, solc }
    }

    pub fn path(&self, rel: &str) -> PathBuf {
        self.dir.path().join(rel)
    }

    pub fn write(&self, rel: &str, text: &str) {
        let path = self.path(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    pub fn edit(&self, rel: &str, from: &str, to: &str) {
        let text = fs::read_to_string(self.path(rel)).unwrap();
        assert!(text.contains(from), "{rel} has no `{from}`");
        self.write(rel, &text.replace(from, to));
    }

    pub fn run(&self, args: &[&str]) -> Output {
        cli().args(args).env("BARCHAN_SOLC", &self.solc).current_dir(self.dir.path()).output().unwrap()
    }

    /// The whole JSON report of a command, and its exit status.
    pub fn report(&self, args: &[&str]) -> (Value, Option<i32>) {
        let out = self.run(&[&["--format", "json"], args].concat());
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout}{stderr}")), out.status.code())
    }

    /// The result of a command that succeeds.
    pub fn ok(&self, args: &[&str]) -> Value {
        let (v, code) = self.report(args);
        assert_eq!(code, Some(0), "{args:?}: {v:#}");
        v["result"].clone()
    }

    /// The diagnostic of a command that fails.
    pub fn fails(&self, args: &[&str]) -> Value {
        let (v, code) = self.report(args);
        assert_ne!(code, Some(0), "{args:?} succeeded: {v:#}");
        v["diagnostic"].clone()
    }

    /// What a command that succeeds prints for a person.
    pub fn human(&self, args: &[&str]) -> String {
        String::from_utf8(self.run(args).stdout).unwrap()
    }
}

/// The CLI without the caller's tools, so a build that needs Bazel or Rattle fails.
pub fn cli() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_barchan"));
    for var in ["ANVIL", "FORGE", "MODULE", "BAZEL_OUTPUT_BASE", "NO_CACHE"] {
        cmd.env_remove(format!("BARCHAN_{var}"));
    }
    cmd.env("BARCHAN_BAZEL", "/nonexistent/bazel");
    cmd
}

/// A solc whose bytecode is the digest of its input, for any file and object name.
pub fn fake_solc(dir: &Path) -> PathBuf {
    let path = dir.join("solc");
    let script = r#"#!/bin/sh
[ "$1" = --version ] && { echo "Version: 0.8.30+commit.73712a01.Linux.g++"; exit; }
input=$(cat)
file=$(printf '%s' "$input" | sed -n 's/.*"sources":{"\([^"]*\)".*/\1/p')
object=$(printf '%s' "$input" | grep -o 'object \\"[A-Za-z0-9]*\\"' | head -n 1 | cut -d'"' -f2 | tr -d '\\')
code=$(printf '%s' "$input" | sha256sum | cut -c1-64)
printf '{"contracts":{"%s":{"%s":{"evm":{"bytecode":{"object":"60%s"},"deployedBytecode":{"object":"%s"}}}}}}' \
  "$file" "$object" "$code" "$code"
"#;
    super::write_executable(&path, script);
    path
}

pub fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap())
        .map(|e| (e.file_name().into_string().unwrap(), fs::read(e.path()).unwrap()))
        .collect()
}

/// The examples `batch` and `batch_lib` in `ws`, and `batch` published there as the real build did: with the export and
/// the proof record of `real-batch_lib.txt` and `real-batch-proof.json`, and bytecode from the fake solc.
pub fn proved_batch(ws: &Workspace) -> PathBuf {
    publish_batch(ws, |mir| mir).unwrap()
}

/// `proved_batch` with another export under the same proof record.
pub fn publish_batch(ws: &Workspace, edit: impl Fn(String) -> String) -> anyhow::Result<PathBuf> {
    publish_batch_with(ws, Profile::Default, edit)
}

/// `publish_batch` under the solc `profile`.
pub fn publish_batch_with(
    ws: &Workspace,
    profile: Profile,
    edit: impl Fn(String) -> String,
) -> anyhow::Result<PathBuf> {
    for file in [
        "batch/contract.barchan",
        "batch/BUILD.bazel",
        "batch_lib/BUILD.bazel",
        "batch_lib/ledger.barchan",
        "batch_lib/policy.barchan",
        "batch_lib/src/lib.rt",
        "batch_lib/proofs/Lib.antt",
    ] {
        let rel = format!("rattle/examples/{file}");
        ws.write(&rel, &fs::read_to_string(super::repo(&rel)).unwrap());
    }
    ws.write("rattle/MODULE.bazel", "module(name = \"barchan\")\n");
    let real = fs::read(super::fixture("lang/real-batch-proof.json")).unwrap();
    let real: Value = serde_json::from_slice(&real).unwrap();
    let text = super::text("lang/real-batch_lib");
    assert_eq!(real["inputs"]["mir_export"]["sha256"], sha256_hex(text.as_bytes()), "one build made both fixtures");
    let text = edit(text);
    let export = barchan::mir::export::parse(&text).unwrap();
    let program = publish::read(&ws.path("rattle/examples/batch")).unwrap();
    let recorded = real["inputs"].as_object().unwrap().iter().filter(|(name, _)| *name != "mir_export");
    let recorded = recorded.map(|(name, v)| (name.clone(), v["sha256"].as_str().unwrap().to_owned()));
    let options = publish::Options {
        program: &program,
        name: "batch",
        export: Some((&export, text.as_bytes())),
        out_root: &ws.path("out"),
        solc: &ws.solc,
        profile,
        proof: real["proof"].clone(),
        inputs: recorded.chain(publish::source_digests(&program.sources)).collect(),
    };
    Ok(publish::build(&options)?.dir)
}

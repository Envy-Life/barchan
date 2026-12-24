//! Tools-free integration tests for RFC 0023 developer experience: project scaffolding (`init`),
//! artifact freshness (`status`), toolchain diagnostics (`doctor`), unchecked translation (`translate`),
//! CLI usage errors, and structured configuration/syntax diagnostics with artifact preservation.
//!
//! Runs in fast CI (`cargo test --locked`) without Rattle, Bazel, `solc`, or Anvil, except for the ignored tests of
//! RFC 0031's client tests and failed first edit.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use barchan::RATTLE_REVISION;
use barchan::artifacts::{self, Options};
use barchan::diagnostics::SCHEMA;
use barchan::mir::export;
use barchan::project::{self, ProjectManifest};
use barchan::tools::{anvil, forge, solc};

const BIN: &str = env!("CARGO_BIN_EXE_barchan");
const MOCK_BAZEL_VERSION: &str = "9.3.1";
const MOCK_COMPILER_HASH: &str = "178810e5606b0129";
const SCAFFOLD_FILES: [&str; 8] = [
    "barchan.json",
    "src/lib.rt",
    "proofs/Lib.antt",
    "ORACLE",
    ".gitignore",
    "README.md",
    "foundry.toml",
    "test/Increment.t.sol",
];

/// Builds a `Command` for `barchan` with all `BARCHAN_*` environment variables cleared so the
/// host environment never leaks into tools-free tests.
fn cli() -> Command {
    let mut cmd = Command::new(BIN);
    for var in [
        "BARCHAN_SOLC",
        "BARCHAN_BAZEL",
        "BARCHAN_ANVIL",
        "BARCHAN_FORGE",
        "BARCHAN_MODULE",
        "BARCHAN_BAZEL_OUTPUT_BASE",
    ] {
        cmd.env_remove(var);
    }
    for (var, _) in std::env::vars_os() {
        if var.to_string_lossy().starts_with("RATTLE_EVM_") {
            cmd.env_remove(var);
        }
    }
    cmd
}

/// Parses stdout of a `--format json` command as a JSON value, reporting stdout/stderr on failure.
fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON on stdout (exit={:?}): {e}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            out.status.code()
        )
    })
}

/// Reads every file in `dir` (non-recursively) into a sorted `(filename -> bytes)` snapshot.
fn snapshot_dir(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut files = BTreeMap::new();
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        assert!(path.is_file(), "expected regular file in artifact dir: {}", path.display());
        let name = entry.file_name().to_string_lossy().into_owned();
        files.insert(name, fs::read(&path).unwrap());
    }
    files
}

/// Publishes a synthetic `proved` artifact directory under `<proj>/out/counter/` matching the
/// project's current source inputs, using `common::fake_solc` and `tests/fixtures/real-counter.txt`.
fn publish_proved_counter(proj: &Path, solc_path: &Path) -> PathBuf {
    publish_counter(proj, solc_path, artifacts::PROVED)
}

fn publish_counter(proj: &Path, solc_path: &Path, proof_status: &str) -> PathBuf {
    let manifest = ProjectManifest::load(proj).unwrap();
    let export_text = common::text("real-counter");
    let parsed = export::parse(&export_text).unwrap();
    let inputs = project::expected_source_inputs(proj, &manifest).unwrap();
    let out_root = proj.join(&manifest.out);
    let opts = Options {
        export: &parsed,
        export_bytes: export_text.as_bytes(),
        out_root: &out_root,
        solc: solc_path,
        profile: solc::Profile::Default,
        proof: json!({ "status": proof_status }),
        inputs,
    };
    artifacts::build(&opts, None).unwrap().dir
}

/// A minimal fake `rattle/` Bazel module and companion executable stubs for tools-free `doctor` and
/// `build` preflight tests.
struct MockToolchain {
    module: PathBuf,
    bin: PathBuf,
    solc_ok: PathBuf,
    solc_wrong: PathBuf,
    anvil: PathBuf,
    forge: PathBuf,
    bazel: PathBuf,
    formatter: PathBuf,
}

impl MockToolchain {
    fn create(root: &Path) -> Self {
        let module = root.join("rattle");
        let rattle_submodule = root.join("vendor/rattle/rattle");
        let bin = root.join("bin");
        fs::create_dir_all(&module).unwrap();
        fs::create_dir_all(rattle_submodule.join("build")).unwrap();
        fs::create_dir_all(&bin).unwrap();

        fs::write(module.join("MODULE.bazel"), "module(name = \"barchan\")\n").unwrap();
        fs::write(module.join(".bazelversion"), format!("{MOCK_BAZEL_VERSION}\n")).unwrap();
        fs::write(module.join("COMPILER_HASH"), format!("{MOCK_COMPILER_HASH}\n")).unwrap();
        fs::write(module.join("setup.bazelrc"), "# mock bazelrc\n").unwrap();
        fs::write(rattle_submodule.join("MODULE.bazel"), "module(name = \"rattle\")\n").unwrap();
        fs::write(rattle_submodule.join("build/rattle"), b"").unwrap();
        fs::write(root.join("vendor/rattle/.git"), "gitdir: .git\n").unwrap();

        common::write_executable(&bin.join("git"), &format!("#!/bin/sh\necho \"{RATTLE_REVISION}\"\n"));

        let solc_ok = common::fake_solc(&bin);
        let solc_wrong = bin.join("solc-wrong");
        common::write_executable(
            &solc_wrong,
            "#!/bin/sh\necho \"solc, the solidity compiler commandline interface\"\necho \"Version: 0.8.29+commit.ab55807c.Linux.g++\"\n",
        );

        let anvil_bin = bin.join("anvil");
        common::write_executable(
            &anvil_bin,
            &format!("#!/bin/sh\necho \"anvil Version: {v}-v{v}\"\n", v = anvil::VERSION),
        );

        let forge_bin = bin.join("forge");
        common::write_executable(
            &forge_bin,
            &format!("#!/bin/sh\necho \"forge Version: {v}-v{v}\"\n", v = forge::VERSION),
        );

        let bazel_bin = bin.join("bazel");
        common::write_executable(&bazel_bin, &format!("#!/bin/sh\necho \"bazel {MOCK_BAZEL_VERSION}\"\n"));

        let formatter = bin.join("rattle-format");
        common::write_executable(&formatter, "#!/bin/sh\nprintf 'fn f(x: u8) -> u8 {\\n    x\\n}\\n' > \"$1\"\n");

        Self { module, bin, solc_ok, solc_wrong, anvil: anvil_bin, forge: forge_bin, bazel: bazel_bin, formatter }
    }

    /// Returns a `PATH` string with `self.bin` prepended so `git` resolves to the mock stub.
    fn path_env(&self) -> String {
        match std::env::var("PATH") {
            Ok(existing) if !existing.is_empty() => format!("{}:{existing}", self.bin.display()),
            _ => self.bin.display().to_string(),
        }
    }
}

#[test]
fn init_scaffolds_project_and_rejects_conflicts_preserving_user_files() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("my-first-contract");

    // 1. Fresh init in JSON mode derives `my_first_contract` from hyphenated directory name.
    let out = cli().args(["init", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let body = parse_json(&out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["command"], "init");
    assert_eq!(body["ok"], true);
    assert_eq!(body["exit_code"], 0);
    assert_eq!(body["verification_layer"]["checked_build"], false);
    assert_eq!(body["verification_layer"]["unchecked_translation"], false);
    assert_eq!(body["verification_layer"]["lean_proof"], "none");
    assert_eq!(body["result"]["name"], "my_first_contract");

    let forbidden_prefixes = [
        tmp.path().to_str().unwrap(),
        proj.to_str().unwrap(),
        env!("CARGO_MANIFEST_DIR"),
        "/home/",
        "/tmp/",
        "/Users/",
        "/var/",
        "/private/",
        "file://",
    ];
    for rel in SCAFFOLD_FILES {
        let path = proj.join(rel);
        assert!(path.is_file(), "expected scaffold file {}", path.display());
        let content = fs::read_to_string(&path).unwrap();
        for forbidden in forbidden_prefixes {
            assert!(!content.contains(forbidden), "{rel} must not contain absolute path `{forbidden}`:\n{content}");
        }
    }

    let manifest = ProjectManifest::load(&proj).unwrap();
    assert_eq!(manifest.name, "my_first_contract");
    assert!(!manifest.out.is_absolute());
    assert!(!manifest.oracle.is_absolute());

    // 2. Re-running init over modified user files fails with exit 9 and preserves every byte.
    let custom_source =
        b"// custom user contract that must survive init conflict\npub fn increment(x: u8) -> u8 { x + 1 }\n";
    fs::write(proj.join("src/lib.rt"), custom_source).unwrap();

    let conflict_json = cli().args(["init", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(conflict_json.status.code(), Some(9));
    let body = parse_json(&conflict_json);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 9);
    assert_eq!(body["diagnostic"]["category"], "init_conflict");
    assert_eq!(body["diagnostic"]["stage"], "init");
    let conflicting: Vec<&str> = body["diagnostic"]["details"]["conflicting"]
        .as_array()
        .expect("conflicting list")
        .iter()
        .filter_map(Value::as_str)
        .collect();
    for rel in SCAFFOLD_FILES {
        assert!(conflicting.contains(&rel), "missing `{rel}` in conflicting paths: {conflicting:?}");
    }
    assert_eq!(fs::read(proj.join("src/lib.rt")).unwrap(), custom_source);

    // 3. Human mode explains the conflict on stderr, exits 9, and keeps user content untouched.
    let conflict_human = cli().args(["init", proj.to_str().unwrap(), "--format", "human"]).output().unwrap();
    assert_eq!(conflict_human.status.code(), Some(9));
    let stderr = String::from_utf8_lossy(&conflict_human.stderr);
    assert!(stderr.contains("error[init_conflict] (stage: init)"), "stderr:\n{stderr}");
    assert!(stderr.contains("src/lib.rt"), "stderr:\n{stderr}");
    assert_eq!(fs::read(proj.join("src/lib.rt")).unwrap(), custom_source);

    // 4. `--name` overrides the derived crate name even for a directory starting with digits.
    let named_dir = tmp.path().join("123-tally-dir");
    let named_out = cli()
        .args(["init", named_dir.to_str().unwrap(), "--name", "custom_tally", "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(named_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&named_out.stderr));
    let body = parse_json(&named_out);
    assert_eq!(body["ok"], true);
    assert_eq!(body["result"]["name"], "custom_tally");
    assert_eq!(ProjectManifest::load(&named_dir).unwrap().name, "custom_tally");
}

#[test]
fn status_reports_absent_current_and_stale_without_mutating_artifacts() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");

    let init_out = cli().args(["init", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(init_out.status.code(), Some(0));

    // 1. Before any build, artifacts are absent.
    let absent_out = cli().args(["status", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(absent_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&absent_out.stderr));
    let body = parse_json(&absent_out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["command"], "status");
    assert_eq!(body["ok"], true);
    assert_eq!(body["verification_layer"]["checked_build"], false);
    assert_eq!(body["verification_layer"]["lean_proof"], "none");
    assert_eq!(body["artifacts"]["status"], "absent");
    assert!(body["artifacts"]["proof_status"].is_null());
    assert_eq!(body["artifacts"]["changed_inputs"], json!([]));

    // 2. Simulate a published `out/counter/` matching current source digests.
    let fake_solc = common::fake_solc(tmp.path());
    let artifact_dir = publish_proved_counter(&proj, &fake_solc);
    let before = snapshot_dir(&artifact_dir);
    assert!(before.contains_key("build.json"));

    let current_out = cli().args(["status", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(current_out.status.code(), Some(0));
    let body = parse_json(&current_out);
    assert_eq!(body["ok"], true);
    assert_eq!(body["artifacts"]["status"], "current");
    assert_eq!(body["artifacts"]["proof_status"], "proved");
    assert_eq!(body["artifacts"]["changed_inputs"], json!([]));
    assert_eq!(body["artifacts"]["preserved"], true);

    // 3. Edit `src/lib.rt`; `status` reports stale without mutating any artifact file.
    fs::write(
        proj.join("src/lib.rt"),
        "#[total]\npub fn increment(x: u8) -> u8 requires { x < 254 } ensures { result ≡ x + 2 } { x + 2 }\n",
    )
    .unwrap();

    let stale_out = cli().args(["status", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(stale_out.status.code(), Some(0));
    let body = parse_json(&stale_out);
    assert_eq!(body["ok"], true);
    assert_eq!(body["artifacts"]["status"], "stale");
    assert_eq!(body["artifacts"]["proof_status"], "proved");
    assert_eq!(body["artifacts"]["changed_inputs"], json!(["src/lib.rt"]));
    assert_eq!(body["artifacts"]["preserved"], true);

    let stale_human = cli().args(["status", proj.to_str().unwrap(), "--format", "human"]).output().unwrap();
    assert_eq!(stale_human.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&stale_human.stdout);
    assert!(stdout.contains("stale"), "stdout:\n{stdout}");
    assert!(stdout.contains("src/lib.rt"), "stdout:\n{stdout}");
    assert!(stdout.contains("(the published build, not these sources)"), "stdout:\n{stdout}");

    assert_eq!(snapshot_dir(&artifact_dir), before, "status must never mutate published artifacts");
}

#[test]
fn doctor_diagnoses_missing_and_mismatched_tools_in_human_and_json() {
    let tmp = tempfile::tempdir().unwrap();
    let mock = MockToolchain::create(tmp.path());
    let path_env = mock.path_env();

    let run_doctor = |format: &str, solc_path: &Path| {
        cli()
            .env("PATH", &path_env)
            .args([
                "doctor",
                "--format",
                format,
                "--module",
                mock.module.to_str().unwrap(),
                "--solc",
                solc_path.to_str().unwrap(),
                "--anvil",
                mock.anvil.to_str().unwrap(),
                "--forge",
                mock.forge.to_str().unwrap(),
                "--bazel",
                mock.bazel.to_str().unwrap(),
                "--formatter",
                mock.formatter.to_str().unwrap(),
            ])
            .output()
            .unwrap()
    };

    // 1. Missing `solc` -> exit 3, `missing_tool`, next action suggests `setup-toolchain.sh --only solc`.
    let missing_solc = Path::new("/nonexistent/solc");
    let out = run_doctor("json", missing_solc);
    assert_eq!(out.status.code(), Some(3));
    let body = parse_json(&out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["command"], "doctor");
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 3);
    assert_eq!(body["diagnostic"]["category"], "missing_tool");
    assert_eq!(body["diagnostic"]["stage"], "doctor");
    let next_action = body["diagnostic"]["next_action"].as_str().expect("next_action");
    assert!(
        next_action.contains("setup-toolchain.sh --only solc"),
        "expected solc setup hint in next_action, got: {next_action}"
    );

    let out_human = run_doctor("human", missing_solc);
    assert_eq!(out_human.status.code(), Some(3));
    let stdout = String::from_utf8_lossy(&out_human.stdout);
    let stderr = String::from_utf8_lossy(&out_human.stderr);
    assert!(stdout.contains(&format!("FAIL solc is {}", solc::VERSION)), "stdout:\n{stdout}");
    assert!(stdout.contains("setup-toolchain.sh --only solc"), "stdout:\n{stdout}");
    assert!(stderr.contains("error[missing_tool] (stage: doctor)"), "stderr:\n{stderr}");

    // 2. Wrong-version `solc` (0.8.29) -> exit 3, `mismatched_tool`, details.checks names the check.
    let out = run_doctor("json", &mock.solc_wrong);
    assert_eq!(out.status.code(), Some(3));
    let body = parse_json(&out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 3);
    assert_eq!(body["diagnostic"]["category"], "mismatched_tool");
    assert_eq!(body["diagnostic"]["stage"], "doctor");
    let checks = body["diagnostic"]["details"]["checks"].as_array().expect("details.checks array");
    let solc_check = checks
        .iter()
        .find(|c| c["check"].as_str().is_some_and(|s| s.starts_with("solc is ")))
        .expect("solc check entry in details.checks");
    assert_eq!(solc_check["ok"], false);
    assert_eq!(solc_check["category"], "mismatched_tool");
    assert!(
        solc_check["error"].as_str().is_some_and(|e| e.contains("0.8.29")),
        "expected wrong version in error: {solc_check}"
    );

    let out_human = run_doctor("human", &mock.solc_wrong);
    assert_eq!(out_human.status.code(), Some(3));
    let stdout = String::from_utf8_lossy(&out_human.stdout);
    let stderr = String::from_utf8_lossy(&out_human.stderr);
    assert!(stdout.contains("0.8.29"), "stdout:\n{stdout}");
    assert!(stderr.contains("error[mismatched_tool] (stage: doctor)"), "stderr:\n{stderr}");

    // 3. All pinned tools present -> exit 0, `ok == true`, no verification layer claimed.
    let ok_out = run_doctor("json", &mock.solc_ok);
    assert_eq!(ok_out.status.code(), Some(0), "stdout: {}", String::from_utf8_lossy(&ok_out.stdout));
    let body = parse_json(&ok_out);
    assert_eq!(body["ok"], true);
    assert_eq!(body["verification_layer"]["checked_build"], false);
    assert_eq!(body["verification_layer"]["lean_proof"], "none");
}

#[test]
fn translate_preserves_unchecked_layer_and_rejects_missing_solc_structured() {
    let tmp = tempfile::tempdir().unwrap();
    let out_root = tmp.path().join("out");
    let fake_solc = common::fake_solc(tmp.path());
    let fixture = common::fixture("real-counter.txt");

    // 1. Successful translate reports unchecked translation layer and never claims a checked build.
    let ok_out = cli()
        .args([
            "translate",
            fixture.to_str().unwrap(),
            "--out",
            out_root.to_str().unwrap(),
            "--solc",
            fake_solc.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(ok_out.status.code(), Some(0), "stdout: {}", String::from_utf8_lossy(&ok_out.stdout));
    let body = parse_json(&ok_out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["command"], "translate");
    assert_eq!(body["ok"], true);
    assert_eq!(body["exit_code"], 0);
    assert_eq!(body["verification_layer"]["unchecked_translation"], true);
    assert_eq!(body["verification_layer"]["checked_build"], false);
    assert_eq!(body["verification_layer"]["host_run"], false);
    assert_eq!(body["verification_layer"]["evm_test"], false);
    assert_eq!(body["verification_layer"]["lean_proof"], "none");
    assert_eq!(body["artifacts"]["status"], "current");
    assert_eq!(body["artifacts"]["proof_status"], "unchecked");

    let published_dir = out_root.join("counter");
    let before = snapshot_dir(&published_dir);
    assert!(before.contains_key("build.json"));

    // 2. Failing translate with missing solc exits 3, emits `missing_tool`, and preserves prior build.
    let fail_out = cli()
        .args([
            "translate",
            fixture.to_str().unwrap(),
            "--out",
            out_root.to_str().unwrap(),
            "--solc",
            "/nonexistent/solc",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(3));
    let body = parse_json(&fail_out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 3);
    assert_eq!(body["diagnostic"]["category"], "missing_tool");
    assert_eq!(body["artifacts"]["preserved"], true);
    assert_eq!(body["artifacts"]["status"], "stale");
    assert_eq!(body["artifacts"]["proof_status"], "unchecked");
    assert_eq!(snapshot_dir(&published_dir), before, "failed translate must not overwrite prior artifacts");

    // 3. Failing translate into a fresh output root reports no prior artifacts.
    let fresh_out = tmp.path().join("fresh-out");
    let fresh_fail = cli()
        .args([
            "translate",
            fixture.to_str().unwrap(),
            "--out",
            fresh_out.to_str().unwrap(),
            "--solc",
            "/nonexistent/solc",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(fresh_fail.status.code(), Some(3));
    let body = parse_json(&fresh_fail);
    assert_eq!(body["diagnostic"]["category"], "missing_tool");
    assert!(body["artifacts"].is_null());
    assert!(!fresh_out.exists());
}

#[test]
fn usage_error_emits_structured_json_with_exit_2() {
    for args in [["--format", "json", "--no-such-flag"].as_slice(), ["--format=json", "--no-such-flag"].as_slice()] {
        let out = cli().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let body = parse_json(&out);
        assert_eq!(body["schema"], SCHEMA);
        assert_eq!(body["ok"], false);
        assert_eq!(body["exit_code"], 2);
        assert_eq!(body["diagnostic"]["category"], "usage");
        assert_eq!(body["verification_layer"]["checked_build"], false);
        assert_eq!(body["verification_layer"]["lean_proof"], "none");
    }
}

#[test]
fn contract_syntax_error_reports_location_and_exit_4() {
    let tmp = tempfile::tempdir().unwrap();

    // 1a. Malformed JSON syntax in `barchan.json` fails at Stage::Config before Bazel.
    let bad_json_proj = tmp.path().join("bad-json");
    fs::create_dir_all(&bad_json_proj).unwrap();
    fs::write(bad_json_proj.join("barchan.json"), "{ \"schema\": ").unwrap();

    let out = cli()
        .args(["build", bad_json_proj.to_str().unwrap(), "--bazel", "/nonexistent/bazel", "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 4);
    assert_eq!(body["diagnostic"]["stage"], "config");
    assert_eq!(body["diagnostic"]["category"], "syntax_error");

    // 1b. Invalid manifest field in `barchan.json` fails at Stage::Config with `config_error`.
    let bad_field_proj = tmp.path().join("bad-field");
    fs::create_dir_all(&bad_field_proj).unwrap();
    fs::write(
        bad_field_proj.join("barchan.json"),
        r#"{"schema":"barchan.project/1","name":"UpperCase","functions":["increment"]}"#,
    )
    .unwrap();

    let out = cli()
        .args(["build", bad_field_proj.to_str().unwrap(), "--bazel", "/nonexistent/bazel", "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 4);
    assert_eq!(body["diagnostic"]["stage"], "config");
    assert_eq!(body["diagnostic"]["category"], "config_error");

    // 2. Invalid `CONTRACT` syntax passes preflight on a mock module, fails in `Wrapper::load`
    //    before Bazel is ever invoked, reports exact `CONTRACT` line/column, and preserves prior artifacts.
    let mock = MockToolchain::create(&tmp.path().join("mock-env"));
    let proj = tmp.path().join("counter");
    let init_out = cli().args(["init", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(init_out.status.code(), Some(0));

    let artifact_dir = publish_proved_counter(&proj, &mock.solc_ok);
    let before = snapshot_dir(&artifact_dir);

    // Put a syntax error on line 2, column 3 of CONTRACT.
    fs::write(proj.join("CONTRACT"), "# header comment\n  ?\n").unwrap();

    let out = cli()
        .args([
            "build",
            proj.to_str().unwrap(),
            "--module",
            mock.module.to_str().unwrap(),
            "--bazel",
            "/nonexistent/bazel",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(4),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let body = parse_json(&out);
    assert_eq!(body["schema"], SCHEMA);
    assert_eq!(body["command"], "build");
    assert_eq!(body["ok"], false);
    assert_eq!(body["exit_code"], 4);
    assert_eq!(body["diagnostic"]["stage"], "config");
    assert_eq!(body["diagnostic"]["category"], "syntax_error");

    let loc = &body["diagnostic"]["location"];
    assert!(
        loc["file"].as_str().is_some_and(|f| f.ends_with("CONTRACT")),
        "expected location.file ending with CONTRACT, got: {loc}"
    );
    assert_eq!(loc["line"], 2);
    assert_eq!(loc["column"], 3);

    assert_eq!(body["artifacts"]["status"], "stale");
    assert_eq!(body["artifacts"]["preserved"], true);
    assert_eq!(body["artifacts"]["proof_status"], "proved");
    assert_eq!(body["artifacts"]["changed_inputs"], json!(["CONTRACT"]));
    assert_eq!(snapshot_dir(&artifact_dir), before, "failed build must preserve previous artifacts untouched");
}

#[test]
fn diagnostic_edge_cases_avoid_false_positive_categories() {
    let tmp = tempfile::tempdir().unwrap();

    // 1. Missing ORACLE in test-artifacts is config_error (exit 4), never test_failure (exit 8).
    let out = cli()
        .args([
            "test-artifacts",
            tmp.path().to_str().unwrap(),
            "--oracle",
            tmp.path().join("missing-ORACLE").to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["diagnostic"]["category"], "config_error");
    assert_eq!(body["diagnostic"]["stage"], "config");

    // 2. Missing or malformed MIR in `translate` is config_error (exit 4), never proof_failure (exit 5).
    let out = cli()
        .args(["translate", tmp.path().join("no-such-mir.txt").to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["diagnostic"]["category"], "config_error");

    let bad_mir = tmp.path().join("bad.txt");
    fs::write(&bad_mir, "not a mir export\n").unwrap();
    let out = cli().args(["translate", bad_mir.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["diagnostic"]["category"], "syntax_error");

    // 3. Invalid --name in `init` is usage (exit 2); initializing over a regular file is init_conflict (exit 9).
    for bad_name in ["BadName", "foo-bar", "a.b"] {
        let out = cli()
            .args(["init", tmp.path().join("ok-dir").to_str().unwrap(), "--name", bad_name, "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2), "name {bad_name} should exit 2");
        let body = parse_json(&out);
        assert_eq!(body["diagnostic"]["category"], "usage", "name {bad_name}");
    }

    // 3b. Deleted src/lib.rt fails fast in Stage::Config (exit 4) without invoking Bazel.
    let missing_src = tmp.path().join("missing-src");
    assert_eq!(cli().args(["init", missing_src.to_str().unwrap()]).output().unwrap().status.code(), Some(0));
    fs::remove_file(missing_src.join("src/lib.rt")).unwrap();
    let mock_fast = MockToolchain::create(&tmp.path().join("mock-missing-src"));
    let out = cli()
        .args([
            "build",
            missing_src.to_str().unwrap(),
            "--module",
            mock_fast.module.to_str().unwrap(),
            "--solc",
            mock_fast.solc_ok.to_str().unwrap(),
            "--bazel",
            "/nonexistent/bazel",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["diagnostic"]["category"], "config_error");
    assert_eq!(body["diagnostic"]["stage"], "config");

    // 3c. `watch --max-runs 0` exits 0 without running any build cycle.
    let out = cli()
        .args([
            "watch",
            missing_src.to_str().unwrap(),
            "--max-runs",
            "0",
            "--bazel",
            "/nonexistent/bazel",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(out.stdout.is_empty(), "expected 0 events for --max-runs 0");

    let regular_file = tmp.path().join("not-a-dir");
    fs::write(&regular_file, "hello").unwrap();
    let out = cli().args(["init", regular_file.to_str().unwrap(), "--format", "json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(9));
    let body = parse_json(&out);
    assert_eq!(body["diagnostic"]["category"], "init_conflict");

    // 4. Tampered runtime.hex in an existing artifact directory reports preserved == false on failure.
    let mock = MockToolchain::create(&tmp.path().join("mock-tampered"));
    let proj_dir = tmp.path().join("tampered-proj");
    let init_out = cli().args(["init", proj_dir.to_str().unwrap(), "--name", "counter"]).output().unwrap();
    assert_eq!(init_out.status.code(), Some(0));
    let artifact_dir = publish_proved_counter(&proj_dir, &mock.solc_ok);
    fs::write(artifact_dir.join("runtime.hex"), "0xdeadbeef\n").unwrap();
    fs::write(proj_dir.join("CONTRACT"), "item f(uint256) ->\n  bad\n").unwrap();
    let out = cli()
        .args([
            "build",
            proj_dir.to_str().unwrap(),
            "--module",
            mock.module.to_str().unwrap(),
            "--solc",
            mock.solc_ok.to_str().unwrap(),
            "--bazel",
            "/nonexistent/bazel",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    let body = parse_json(&out);
    assert_eq!(body["artifacts"]["status"], "stale");
    assert_eq!(body["artifacts"]["preserved"], false);
}

/// RFC 0028: a project, schema or environment from before the Barchan rename is rejected with a pointer to
/// the migration guide, before any file is written.
#[test]
fn legacy_names_are_rejected_before_anything_is_written() {
    let tmp = tempfile::tempdir().unwrap();
    let legacy = r#"{"schema":"rattle-evm.project/1","name":"counter","functions":["increment"]}"#;
    let current = r#"{"schema":"barchan.project/1","name":"counter","functions":["increment"]}"#;
    type Files<'a> = &'a [(&'a str, &'a str)];
    let cases: [(&str, Files, &str); 3] = [
        ("only_legacy", &[("rattle-evm.json", legacy)], "rename it to barchan.json"),
        ("both", &[("rattle-evm.json", legacy), ("barchan.json", current)], "both exist"),
        ("mixed_schema", &[("barchan.json", legacy)], "predates the Barchan rename"),
    ];
    for (name, files, expected) in cases {
        let proj = tmp.path().join(name);
        fs::create_dir_all(&proj).unwrap();
        fs::write(proj.join("ORACLE"), "increment 1 -> 2\n").unwrap();
        for (file, body) in files {
            fs::write(proj.join(file), body).unwrap();
        }
        let before = snapshot_dir(&proj);
        for args in [&["status"][..], &["build"][..], &["init"][..]] {
            if args[0] == "init" && name == "mixed_schema" {
                continue;
            }
            let out = cli().args(args).arg(&proj).output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{name} {args:?} should fail");
            assert!(stderr.contains(expected), "{name} {args:?}: expected `{expected}` in:\n{stderr}");
            assert!(stderr.contains("docs/migrating-to-barchan.md"), "{name} {args:?}:\n{stderr}");
            assert_eq!(snapshot_dir(&proj), before, "{name} {args:?} changed the project");
        }
    }

    // A preserved build must not turn a mixed-schema manifest into a mere "stale" status.
    let built = tmp.path().join("mixed_with_build");
    fs::create_dir_all(built.join("out/counter")).unwrap();
    fs::write(built.join("barchan.json"), legacy).unwrap();
    fs::write(built.join("out/counter/build.json"), "{}\n").unwrap();
    let out = cli().args(["status"]).arg(&built).output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("predates the Barchan rename"), "{stderr}");

    // `verify` refuses a pre-rename project before it reads evidence or writes a report.
    let report = tmp.path().join("verify-report.json");
    let out = cli()
        .arg("verify")
        .arg(tmp.path().join("only_legacy"))
        .args(["--evidence", "/nonexistent", "--skip-lean", "--out"])
        .arg(&report)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("docs/migrating-to-barchan.md"), "{stderr}");
    assert!(!report.exists(), "verify wrote a report for a refused project");

    let out = cli().env("RATTLE_EVM_SOLC", "/nowhere/solc").args(["--format", "json", "doctor"]).output().unwrap();
    assert!(!out.status.success());
    let report = parse_json(&out);
    let text = report.to_string();
    assert!(text.contains("RATTLE_EVM_SOLC -> BARCHAN_SOLC"), "{text}");
}

/// Runs `client-test` on `proj` and returns the exit code and report.
fn client_test(proj: &Path, envs: &[(&str, &Path)]) -> (Option<i32>, Value) {
    let mut cmd = cli();
    cmd.args(["client-test", proj.to_str().unwrap(), "--format", "json"]).envs(envs.iter().copied());
    let out = cmd.output().unwrap();
    (out.status.code(), parse_json(&out))
}

/// RFC 0031: neither client tests nor a CI gate may accept a build of other sources, whatever Forge would say.
#[test]
fn client_tests_and_status_check_refuse_a_build_of_other_sources() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    let forge_ran = tmp.path().join("forge-ran");
    let forge = tmp.path().join("forge");
    common::write_executable(&forge, &format!("#!/bin/sh\ntouch '{}'\n", forge_ran.display()));
    let gate = || {
        let out = cli().args(["status", "--check", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
        (out.status.code(), parse_json(&out))
    };
    let refused = |status: &str, reason: &str| {
        for (code, report) in [client_test(&proj, &[("BARCHAN_FORGE", &forge)]), gate()] {
            assert_eq!(code, Some(11), "{report}");
            assert_eq!(report["diagnostic"]["category"], "stale_artifacts");
            assert_eq!(report["artifacts"]["status"], status);
            assert_eq!(report["verification_layer"]["evm_test"], false);
            assert!(report["result"].is_null());
            let message = report["diagnostic"]["message"].as_str().unwrap();
            assert!(message.contains(reason), "{message}");
        }
        assert!(!forge_ran.exists(), "forge must not run");
    };

    refused("absent", "there is no build");
    // The step to take must lead to the artifacts that this command reads.
    let out = tmp.path().join("elsewhere");
    let out = out.to_str().unwrap();
    let mut check = cli();
    check.args(["status", "--check", proj.to_str().unwrap(), "--profile", "optimized", "--out", out]);
    let report = parse_json(&check.args(["--format", "json"]).output().unwrap());
    let next = report["diagnostic"]["next_action"].as_str().unwrap();
    assert!(next.starts_with(&format!("Run `barchan build --profile optimized --out {out}`")), "{next}");
    publish_proved_counter(&proj, &common::fake_solc(tmp.path()));
    assert_eq!(gate().0, Some(0));

    let source = proj.join("src/lib.rt");
    let original = fs::read_to_string(&source).unwrap();
    fs::write(&source, original.replace("    x + 1", "    x + 2")).unwrap();
    refused("stale", "changed: src/lib.rt");

    // Restoring the source restores the match. A tampered artifact breaks it again.
    fs::write(&source, original).unwrap();
    assert_eq!(gate().0, Some(0));
    fs::write(proj.join("out/counter/creation.hex"), "0x00\n").unwrap();
    refused("stale", "changed: creation.hex");

    // No Solidity error is behind a missing file.
    publish_proved_counter(&proj, &common::fake_solc(tmp.path()));
    let config = proj.join("foundry.toml");
    let text = fs::read_to_string(&config).unwrap();
    fs::remove_file(&config).unwrap();
    let (code, report) = client_test(&proj, &[("BARCHAN_FORGE", &forge)]);
    assert_eq!(code, Some(8), "{report}");
    assert!(report["diagnostic"]["next_action"].as_str().unwrap().starts_with("Add a `foundry.toml`"), "{report}");
    fs::write(&config, text).unwrap();

    // A translation matches its sources, but nothing proved it.
    fs::remove_dir_all(proj.join("out")).unwrap();
    publish_counter(&proj, &common::fake_solc(tmp.path()), "unchecked");
    refused("current", "whose proof was not checked");
}

/// An edit while `status --check` reads the project may decide the answer, but the answer has to be one: exit 0 with a
/// `current` report, or exit 11 with a `stale` one.
#[test]
fn status_check_reports_what_it_decided_on() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    publish_proved_counter(&proj, &common::fake_solc(tmp.path()));
    let source = proj.join("src/lib.rt");
    let original = fs::read_to_string(&source).unwrap();
    // Each write replaces the file, so that no read sees half of one.
    let write = |text: &str| {
        fs::write(tmp.path().join("next"), text).unwrap();
        fs::rename(tmp.path().join("next"), &source).unwrap();
    };
    let done = AtomicBool::new(false);
    let mut seen = [0, 0];
    thread::scope(|scope| {
        scope.spawn(|| {
            // Bounded, so that a panic below can't leave this running.
            let started = Instant::now();
            while !done.load(Ordering::Relaxed) && started.elapsed() < Duration::from_secs(60) {
                for text in [format!("{original}// edited\n"), original.clone()] {
                    write(&text);
                    thread::sleep(Duration::from_micros(300));
                }
            }
        });
        let mut wrong = vec![];
        for _ in 0..150 {
            let out = cli().args(["status", "--check", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
            let (code, report) = (out.status.code(), parse_json(&out));
            let expected = if code == Some(0) { "current" } else { "stale" };
            seen[usize::from(code == Some(0))] += 1;
            if report["artifacts"]["status"] != expected {
                wrong.push(report);
            }
        }
        done.store(true, Ordering::Relaxed);
        assert!(wrong.is_empty(), "{} of 150, such as {:#}", wrong.len(), wrong[0]);
    });
    assert!(seen.iter().all(|n| *n > 0), "the edits must fall on both sides: {seen:?}");
}

/// The build proves and publishes the sources that it read. If they are not the author's any more, it says so.
#[test]
fn a_build_refuses_sources_that_change_meanwhile() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    fs::create_dir(&proj).unwrap();
    fs::write(proj.join("barchan.json"), r#"{ "schema": "barchan.project/1", "name": "counter" }"#).unwrap();
    let source = proj.join("contract.barchan");
    let program = "contract Counter {\n    fn get() external pure -> uint8 { return 1; }\n}\n";
    let fake = common::fake_solc(tmp.path());
    let solc = tmp.path().join("editing-solc");
    let build = |then: &str| {
        fs::write(&source, program).unwrap();
        let script = format!("#!/bin/sh\n[ \"$1\" = --version ] || {{ {then}; }}\nexec '{}' \"$@\"\n", fake.display());
        common::write_executable(&solc, &script);
        let out = cli().env("BARCHAN_SOLC", &solc).arg("build").arg(&proj).args(["--format", "json"]).output().unwrap();
        (out.status.code(), parse_json(&out))
    };
    let (code, report) = build("true");
    assert_eq!((code, &report["artifacts"]["status"]), (Some(0), &json!("current")), "{report:#}");

    let (code, report) = build(&format!("echo '// edited' >> '{}'", source.display()));
    assert_eq!(code, Some(11), "{report:#}");
    assert_eq!(report["diagnostic"]["category"], "stale_artifacts");
    assert_eq!(report["artifacts"]["status"], "stale");
    assert_eq!(report["artifacts"]["changed_inputs"], json!(["contract.barchan"]));
    assert_eq!(report["artifacts"]["preserved"], false, "this run published it");
    let message = report["diagnostic"]["message"].as_str().unwrap();
    assert!(message.contains("changed during the build (contract.barchan)"), "{message}");
}

/// Sets the pinned tools that `client-test` needs.
fn evm_tools(cmd: &mut Command) -> &mut Command {
    for var in ["BARCHAN_SOLC", "BARCHAN_ANVIL", "BARCHAN_FORGE"] {
        cmd.env(var, std::env::var_os(var).unwrap_or_else(|| panic!("set {var}")));
    }
    cmd
}

fn real_client_test(proj: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let mut cmd = cli();
    let out = evm_tools(&mut cmd).arg("client-test").arg(proj).args(args).args(["--format", "json"]).output().unwrap();
    (out.status.code(), parse_json(&out))
}

/// The scaffolded client tests on a real deployment of `x + 1`, and RFC 0031's repaired expectations against that
/// same code: it still accepts 254.
#[test]
#[ignore = "needs the pinned solc, Anvil and Forge in BARCHAN_SOLC, BARCHAN_ANVIL and BARCHAN_FORGE"]
fn scaffolded_client_tests_tell_one_increment_from_two() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    publish_proved_counter(&proj, &PathBuf::from(std::env::var_os("BARCHAN_SOLC").expect("set BARCHAN_SOLC")));

    let (code, report) = real_client_test(&proj, &[]);
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(report["result"]["passed"], 2);
    assert_eq!(report["verification_layer"]["evm_test"], true);
    assert_eq!(report["verification_layer"]["checked_build"], false);

    let (code, report) = real_client_test(&proj, &["--constructor-args", "0x00"]);
    assert_ne!(code, Some(0), "{report}");
    assert!(report["diagnostic"]["message"].as_str().unwrap().contains("takes no arguments"), "{report}");

    // Forge alone cannot tell whether `out/` is current, so it must not pass.
    let mut forge = Command::new(std::env::var_os("BARCHAN_FORGE").unwrap());
    forge.args(["test", "--offline", "--use"]).arg(std::env::var_os("BARCHAN_SOLC").unwrap()).current_dir(&proj);
    let out = forge.env_remove("BARCHAN_ADDRESS").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success() && text.contains("run these tests with `barchan client-test`"), "{text}");

    let test = proj.join("test/Increment.t.sol");
    let mut text = fs::read_to_string(&test).unwrap();
    for (from, to) in [
        ("expectReturn(0, 1);", "expectReturn(253, 254);"),
        ("expectReturn(41, 42);", ""),
        ("expectReturn(254, 255);", ""),
        ("expectRevert(255);", "expectRevert(254);"),
    ] {
        assert_eq!(text.matches(from).count(), 1, "{from}");
        text = text.replace(from, to);
    }
    fs::write(&test, &text).unwrap();
    let (code, report) = real_client_test(&proj, &[]);
    assert_eq!(code, Some(8), "{report}");
    assert_eq!(report["diagnostic"]["category"], "test_failure");
    let message = report["diagnostic"]["message"].as_str().unwrap();
    assert!(message.contains("1 of 2") && message.contains("increment(254) should revert"), "{message}");

    fs::write(&test, text.replace("expectRevert(254);", "expectRevert(254)")).unwrap();
    let (code, report) = real_client_test(&proj, &[]);
    assert_eq!(code, Some(8), "{report}");
    assert!(report["diagnostic"]["message"].as_str().unwrap().contains("did not run"), "{report}");

    // No test at all is not a pass.
    fs::write(&test, "// SPDX-License-Identifier: UNLICENSED\npragma solidity 0.8.30;\n").unwrap();
    let (code, report) = real_client_test(&proj, &[]);
    assert_eq!(code, Some(8), "{report}");
}

/// A program has client tests too. This one's constructor takes an argument.
#[test]
#[ignore = "needs the pinned solc, Anvil and Forge in BARCHAN_SOLC, BARCHAN_ANVIL and BARCHAN_FORGE"]
fn client_tests_deploy_a_program_with_its_constructor_arguments() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("offset");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    for unused in ["src/lib.rt", "proofs/Lib.antt", "ORACLE"] {
        fs::remove_file(proj.join(unused)).unwrap();
    }
    let manifest = json!({ "schema": "barchan.project/1", "name": "offset", "functions": [], "out": "out" });
    fs::write(proj.join("barchan.json"), manifest.to_string()).unwrap();
    let program = "contract Offset {
    storage step: uint8;
    constructor(by: uint8) { step = by; }
    fn increment(x: uint8) external view -> uint8 { return x + step; }
}
";
    fs::write(proj.join("contract.barchan"), program).unwrap();
    let mut build = cli();
    let out = evm_tools(&mut build).arg("build").arg(&proj).args(["--format", "json"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));

    let (code, report) = real_client_test(&proj, &[]);
    assert_ne!(code, Some(0), "{report}");
    assert!(report["diagnostic"]["message"].as_str().unwrap().contains("give --constructor-args"), "{report}");
    assert!(report["diagnostic"]["next_action"].as_str().unwrap().contains("--constructor-args HEX"), "{report}");
    let (code, report) = real_client_test(&proj, &["--constructor-args", &format!("0x{:064x}", 1)]);
    assert_eq!(code, Some(0), "{report}");
    // The scaffolded expectations are for 1.
    let (code, report) = real_client_test(&proj, &["--constructor-args", &format!("0x{:064x}", 2)]);
    assert_eq!(code, Some(8), "{report}");

    fs::write(proj.join("contract.barchan"), program.replace("x + step", "x + step + 1")).unwrap();
    let (code, report) = real_client_test(&proj, &["--constructor-args", &format!("0x{:064x}", 1)]);
    assert_eq!(code, Some(11), "{report}");
}

/// Forge's version and a passing report, after `then` has run in the project.
fn passing_forge(path: &Path, then: &str) {
    let script = format!(
        r#"#!/bin/sh
[ "$1" = --version ] && {{ echo "forge Version: 1.5.1-v1.5.1"; exit; }}
echo '{{"test/A.t.sol:A":{{"test_results":{{"test_a()":{{"status":"Success"}}}}}}}}'
{then}
"#
    );
    common::write_executable(path, &script);
}

/// `client-test` with the pinned solc and Anvil and a script in Forge's place.
fn client_test_with(proj: &Path, forge: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let mut cmd = cli();
    evm_tools(&mut cmd)
        .env("BARCHAN_FORGE", forge)
        .envs([("FOUNDRY_MATCH_TEST", "none"), ("DAPP_TEST_FUZZ_RUNS", "1")]);
    let out = cmd.arg("client-test").arg(proj).args(args).args(["--format", "json"]).output().unwrap();
    (out.status.code(), parse_json(&out))
}

/// A pass must be about the current sources and the build that was deployed. Forge says "passed" in every case here.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn client_tests_refuse_what_changes_while_forge_runs() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    let solc = PathBuf::from(std::env::var_os("BARCHAN_SOLC").expect("set BARCHAN_SOLC"));
    let source = proj.join("src/lib.rt");
    let original = fs::read_to_string(&source).unwrap();

    // A second build, of another source.
    fs::write(&source, format!("{original}// edited\n")).unwrap();
    publish_proved_counter(&proj, &solc);
    fs::rename(proj.join("out"), tmp.path().join("other-out")).unwrap();
    fs::write(&source, &original).unwrap();

    let forge = tmp.path().join("forge");
    let edit = "echo '// edited' >> src/lib.rt";
    let swap = format!("rm -r out && cp -r '{}' out", tmp.path().join("other-out").display());
    let settings = "env | grep -E '^(FOUNDRY|DAPP)_' && exit 1; exit 0";
    for (then, code, says) in [
        ("", Some(0), ""),
        (settings, Some(0), ""),
        (edit, Some(11), "changed: src/lib.rt"),
        (
            "echo '// edited' >> test/Increment.t.sol",
            Some(11),
            "the tests changed during the run (test/Increment.t.sol)",
        ),
        ("echo >> foundry.toml", Some(11), "the tests changed during the run (foundry.toml)"),
        (&format!("{edit}; {swap}"), Some(10), "another build replaced"),
        ("exit 3", Some(8), "forge ended with exit status: 3"),
    ] {
        fs::write(&source, &original).unwrap();
        publish_proved_counter(&proj, &solc);
        passing_forge(&forge, then);
        let (found, report) = client_test_with(&proj, &forge, &[]);
        assert_eq!(found, code, "{then}: {report:#}");
        if code != Some(0) {
            assert!(report["diagnostic"]["message"].as_str().unwrap().contains(says), "{then}: {report:#}");
        }
    }

    // An intact build whose creation code installs something else than its runtime.hex.
    fs::write(&source, &original).unwrap();
    let dir = publish_proved_counter(&proj, &solc);
    fs::write(dir.join("runtime.hex"), "0x00\n").unwrap();
    let mut manifest = common::manifest(&dir);
    manifest["outputs"]["runtime.hex"] = json!({ "sha256": artifacts::sha256_hex(b"0x00\n") });
    common::write_manifest(&dir, &manifest);
    passing_forge(&forge, "");
    let (code, report) = client_test_with(&proj, &forge, &[]);
    assert_eq!(code, Some(8), "{report:#}");
    assert!(report["diagnostic"]["message"].as_str().unwrap().contains("differs from"), "{report:#}");
}

/// The same for a program, whose builds have another format.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn client_tests_refuse_another_build_of_a_program() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("one");
    fs::create_dir(&proj).unwrap();
    fs::write(proj.join("barchan.json"), r#"{ "schema": "barchan.project/1", "name": "one" }"#).unwrap();
    fs::write(proj.join("foundry.toml"), "").unwrap();
    let build = |value: u8| {
        let program = format!("contract One {{\n    fn get() external pure -> uint8 {{ return {value}; }}\n}}\n");
        fs::write(proj.join("contract.barchan"), program).unwrap();
        let out = evm_tools(&mut cli()).arg("build").arg(&proj).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    };
    build(2);
    let other = tmp.path().join("other");
    fs::create_dir(&other).unwrap();
    for name in ["out", "contract.barchan"] {
        fs::rename(proj.join(name), other.join(name)).unwrap();
    }
    build(1);
    let forge = tmp.path().join("forge");
    passing_forge(&forge, &format!("rm -r out && cp -r '{0}/out' '{0}/contract.barchan' .", other.display()));
    let (code, report) = client_test_with(&proj, &forge, &[]);
    assert_eq!(code, Some(10), "{report:#}");
    // The replacement is a good build by itself.
    passing_forge(&forge, "");
    let (code, report) = client_test_with(&proj, &forge, &[]);
    assert_eq!(code, Some(0), "{report:#}");
}

/// The Foundry example passes only on a build that is current before and after its tests, or says that it can't tell.
#[test]
#[ignore = "needs the pinned solc, Anvil and Forge in BARCHAN_SOLC, BARCHAN_ANVIL and BARCHAN_FORGE"]
fn the_foundry_example_checks_the_build_again_at_its_end() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
    let solc = PathBuf::from(std::env::var_os("BARCHAN_SOLC").expect("set BARCHAN_SOLC"));
    let source = proj.join("src/lib.rt");
    let original = fs::read_to_string(&source).unwrap();
    fs::write(&source, format!("{original}// edited\n")).unwrap();
    publish_proved_counter(&proj, &solc);
    let other = tmp.path().join("other-out");
    fs::rename(proj.join("out"), &other).unwrap();
    fs::write(&source, &original).unwrap();
    let dir = publish_proved_counter(&proj, &solc);

    let forge = tmp.path().join("forge");
    let real = std::env::var("BARCHAN_FORGE").expect("set BARCHAN_FORGE");
    let run = |dir: &Path, then: &str| {
        // The example runs `forge test` and then `forge script`.
        let script = format!("#!/bin/sh\nif [ \"$1\" = script ]; then {then}; fi\nexec '{real}' \"$@\"\n");
        common::write_executable(&forge, &script);
        let mut cmd = Command::new(common::repo("examples/foundry-first-contract/run.sh"));
        cmd.arg(dir).env("BARCHAN", env!("CARGO_BIN_EXE_barchan"));
        let out = evm_tools(&mut cmd).env("BARCHAN_FORGE", &forge).output().unwrap();
        let text = [out.stdout, out.stderr].concat();
        (out.status.success(), String::from_utf8(text).unwrap())
    };
    let (passed, text) = run(&dir, ":");
    assert!(passed && text.contains("freshness current"), "{text}");
    // A copy elsewhere may be of any source.
    let (passed, text) = run(&other.join("counter"), ":");
    assert!(passed && text.contains("freshness not checked"), "{text}");

    let edit = format!("echo '// edited' >> '{}'", source.display());
    let swap = format!("{edit}; rm -r '{0}'; cp -r '{1}' '{0}'", proj.join("out").display(), other.display());
    for (then, says) in [(edit, "changed: src/lib.rt"), (swap, "changed during the run")] {
        fs::write(&source, &original).unwrap();
        let (passed, text) = run(&dir, &then);
        assert!(!passed && text.contains(says) && !text.contains("first-contract: ok"), "{then}: {text}");
    }
}

mod full_toolchain {
    use super::*;

    /// The same for the real proofs of a crate and of a crate with a `CONTRACT`.
    #[test]
    #[ignore = "needs pinned Rattle, Bazel, and solc (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_proved_build_refuses_sources_that_change_meanwhile() {
        let tmp = tempfile::tempdir().unwrap();
        let bazel = std::env::var("BARCHAN_BAZEL").expect("set BARCHAN_BAZEL");
        for (name, edited) in [("counter", "src/lib.rt"), ("word_div", "CONTRACT")] {
            let proj = tmp.path().join(name);
            if edited == "CONTRACT" {
                let example = common::example_dir(name);
                common::copy_tree(&example.join("src"), &proj.join("src"));
                common::copy_tree(&example.join("proofs"), &proj.join("proofs"));
                fs::copy(example.join("CONTRACT"), proj.join("CONTRACT")).unwrap();
                let functions = json!(["wide_mul", "mul_words", "div_check"]);
                let manifest = json!({ "schema": "barchan.project/1", "name": name, "functions": functions });
                fs::write(proj.join("barchan.json"), manifest.to_string()).unwrap();
            } else {
                assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
            }
            let wrapper = tmp.path().join("bazel");
            let comment = if edited == "CONTRACT" { "# edited" } else { "// edited" };
            let edit = format!("echo '{comment}' >> '{}'", proj.join(edited).display());
            let script = format!("#!/bin/sh\n[ \"$1\" = --version ] || {{ {edit}; }}\nexec '{bazel}' \"$@\"\n");
            common::write_executable(&wrapper, &script);
            let build = |bazel: &Path| {
                let mut cmd = cli();
                cmd.env("BARCHAN_BAZEL", bazel).arg("build").arg(&proj).args(["--format", "json"]);
                let out = cmd.output().unwrap();
                (out.status.code(), parse_json(&out))
            };
            let (code, report) = build(&wrapper);
            assert!(fs::read_to_string(proj.join(edited)).unwrap().contains(comment), "the script did not run");
            assert_eq!(code, Some(11), "{report:#}");
            assert_eq!(report["artifacts"]["status"], "stale");
            assert_eq!(report["artifacts"]["changed_inputs"], json!([edited]));
            let (code, report) = build(Path::new(&bazel));
            assert_eq!((code, &report["artifacts"]["status"]), (Some(0), &json!("current")), "{report:#}");
        }
    }

    /// A source or an oracle that is edited while Anvil runs is not what was tested.
    #[test]
    #[ignore = "needs pinned Rattle, Bazel, solc and Anvil (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_test_run_refuses_a_source_that_changes_meanwhile() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("counter");
        assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
        let source = proj.join("src/lib.rt");
        let anvil = tmp.path().join("anvil");
        let script = format!(
            "#!/bin/sh\n[ \"$1\" = --version ] || echo '// edited' >> '{}'\nexec '{}' \"$@\"\n",
            source.display(),
            std::env::var("BARCHAN_ANVIL").expect("set BARCHAN_ANVIL")
        );
        common::write_executable(&anvil, &script);
        let test = |anvil: Option<&Path>| {
            let mut cmd = cli();
            cmd.arg("test").arg(&proj).args(["--format", "json"]);
            let out = anvil.iter().fold(&mut cmd, |cmd, path| cmd.env("BARCHAN_ANVIL", path)).output().unwrap();
            (out.status.code(), parse_json(&out))
        };
        let (code, report) = test(Some(&anvil));
        assert!(fs::read_to_string(&source).unwrap().ends_with("// edited\n"), "the script did not run");
        assert_eq!(code, Some(11), "{report:#}");
        assert_eq!(report["artifacts"]["status"], "stale");
        assert_eq!(report["verification_layer"]["evm_test"], false);
        // The edit is harmless, so the next run passes.
        assert_eq!(test(None).0, Some(0));

        let script =
            fs::read_to_string(&anvil).unwrap().replace("// edited", "# edited").replace("src/lib.rt", "ORACLE");
        common::write_executable(&anvil, &script);
        let (code, report) = test(Some(&anvil));
        assert_eq!(code, Some(11), "{report:#}");
        assert_eq!(report["artifacts"]["status"], "current");
        let message = report["diagnostic"]["message"].as_str().unwrap();
        assert!(message.contains("the tests changed during the run (ORACLE)"), "{message}");
    }

    /// RFC 0031's first edit on the real prover: the report names the promise, the code and an input, and publishes
    /// nothing for the new source.
    #[test]
    #[ignore = "needs pinned Rattle, Bazel, and solc (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_failed_first_edit_names_the_promise_and_the_code() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("first-edit");
        assert!(cli().args(["init", proj.to_str().unwrap()]).output().unwrap().status.success());
        let source = proj.join("src/lib.rt");
        let text = fs::read_to_string(&source).unwrap();
        fs::write(&source, text.replace("x < 255", "x < 254").replace("    x + 1\n", "    x + 2\n")).unwrap();

        let out = cli()
            .args(["build", proj.to_str().unwrap(), "--format", "json"])
            .env("BARCHAN_MODULE", common::repo("rattle"))
            .env("BARCHAN_SOLC", std::env::var_os("BARCHAN_SOLC").expect("set BARCHAN_SOLC"))
            .env("BARCHAN_BAZEL", std::env::var_os("BARCHAN_BAZEL").expect("set BARCHAN_BAZEL"))
            .output()
            .unwrap();
        let report = parse_json(&out);
        assert_eq!(out.status.code(), Some(5), "{report}");
        let diag = &report["diagnostic"];
        assert_eq!(
            diag["message"],
            "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1"
        );
        assert_eq!(diag["location"], json!({ "file": "src/lib.rt", "line": 6, "column": 5 }));
        assert_eq!(diag["related"][0]["location"], json!({ "file": "src/lib.rt", "line": 8, "column": 5 }));
        assert!(diag["details"]["timings"]["source_proof"].as_f64().unwrap() > 0.0);
        assert_eq!(report["artifacts"]["status"], "absent");
        assert!(!proj.join("out").exists());
    }
}

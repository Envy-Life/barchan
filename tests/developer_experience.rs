//! Tools-free integration tests for RFC 0023 developer experience: project scaffolding (`init`),
//! artifact freshness (`status`), toolchain diagnostics (`doctor`), unchecked translation (`translate`),
//! CLI usage errors, and structured configuration/syntax diagnostics with artifact preservation.
//!
//! Runs in fast CI (`cargo test --locked`) without Rattle, Bazel, `solc`, or Anvil.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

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
const SCAFFOLD_FILES: [&str; 6] =
    ["barchan.json", "src/lib.rt", "proofs/Lib.antt", "ORACLE", ".gitignore", "README.md"];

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

/// Writes an executable shell script at `path`.
fn write_script(path: &Path, body: &str) {
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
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
        proof: json!({ "status": artifacts::PROVED }),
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

        write_script(&bin.join("git"), &format!("#!/bin/sh\necho \"{RATTLE_REVISION}\"\n"));

        let solc_ok = common::fake_solc(&bin);
        let solc_wrong = bin.join("solc-wrong");
        write_script(
            &solc_wrong,
            "#!/bin/sh\necho \"solc, the solidity compiler commandline interface\"\necho \"Version: 0.8.29+commit.ab55807c.Linux.g++\"\n",
        );

        let anvil_bin = bin.join("anvil");
        write_script(&anvil_bin, &format!("#!/bin/sh\necho \"anvil Version: {v}-v{v}\"\n", v = anvil::VERSION));

        let forge_bin = bin.join("forge");
        write_script(&forge_bin, &format!("#!/bin/sh\necho \"forge Version: {v}-v{v}\"\n", v = forge::VERSION));

        let bazel_bin = bin.join("bazel");
        write_script(&bazel_bin, &format!("#!/bin/sh\necho \"bazel {MOCK_BAZEL_VERSION}\"\n"));

        Self { module, bin, solc_ok, solc_wrong, anvil: anvil_bin, forge: forge_bin, bazel: bazel_bin }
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
    assert_eq!(ok_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&ok_out.stderr));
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
    assert_eq!(ok_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&ok_out.stderr));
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

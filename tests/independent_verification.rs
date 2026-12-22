//! Unit and integration tests for RFC 0026 Workstream A:
//! - Standalone local prefix auto-discovery and `Bazel::rattle_revision` without `.git`
//! - Per-project Bazel workspace overlays and concurrent same-name project builds
//! - Hardened stale build detection (profile mismatch, broken `rattle-evm.json`, stray files, `mir_export`)
//! - MIR-to-Lean term rendering (`render_lean_mir_term` + `mir_to_lean_map`)
//! - Portable evidence packaging (`rattle-evm evidence`) and independent 7-claim verification (`rattle-evm verify`)
//!   covering all five RFC 0026 substitutions and the two-version live Anvil deployment test.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

use rattle_evm::RATTLE_REVISION;
use rattle_evm::artifacts::{self, Options, sha256_hex};
use rattle_evm::mir::export;
use rattle_evm::project::{self, Freshness, ProjectManifest};
use rattle_evm::tools::Tool;
use rattle_evm::tools::anvil::{self, Node};
use rattle_evm::tools::bazel::Bazel;
use rattle_evm::tools::solc::Profile;
use rattle_evm::verify::{self, EVIDENCE_SCHEMA, VERIFICATION_SCHEMA};

const BIN: &str = env!("CARGO_BIN_EXE_rattle-evm");

fn cli() -> Command {
    let mut cmd = Command::new(BIN);
    for var in [
        "RATTLE_EVM_SOLC",
        "RATTLE_EVM_BAZEL",
        "RATTLE_EVM_ANVIL",
        "RATTLE_EVM_FORGE",
        "RATTLE_EVM_MODULE",
        "RATTLE_EVM_VERIFICATION",
        "RATTLE_EVM_BAZEL_OUTPUT_BASE",
        "RATTLE_EVM_NO_CACHE",
    ] {
        cmd.env_remove(var);
    }
    cmd
}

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

fn snapshot_dir(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut files = BTreeMap::new();
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        assert!(path.is_file(), "expected regular file: {}", path.display());
        files.insert(entry.file_name().to_string_lossy().into_owned(), fs::read(&path).unwrap());
    }
    files
}

fn mixed_case_address(addr: &str) -> String {
    format!(
        "0x{}",
        addr[2..]
            .chars()
            .enumerate()
            .map(|(i, c)| if i % 2 == 0 { c.to_ascii_uppercase() } else { c })
            .collect::<String>()
    )
}

fn edit_json_file(path: &Path, edit: impl FnOnce(&mut Value)) {
    let mut val: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    edit(&mut val);
    fs::write(path, artifacts::pretty(&val)).unwrap();
}

fn run_verify_json(project_dir: &Path, evidence_dir: &Path, extra_args: &[&str]) -> Output {
    Command::new(BIN)
        .args([
            "verify",
            project_dir.to_str().unwrap(),
            "--evidence",
            evidence_dir.to_str().unwrap(),
            "--format",
            "json",
        ])
        .args(extra_args)
        .output()
        .unwrap()
}

fn assert_verify_fails(project_dir: &Path, evidence_dir: &Path, extra_args: &[&str]) -> Value {
    let out = run_verify_json(project_dir, evidence_dir, extra_args);
    assert_ne!(out.status.code(), Some(0), "expected verify to fail:\n{}", String::from_utf8_lossy(&out.stdout));
    let rep = parse_json(&out)["diagnostic"]["details"].clone();
    assert_eq!(rep["verdict"], "fail");
    rep
}

/// Isolated Bazel `--output_base` for ignored integration tests, shut down on drop so tests never leak
/// `~/.cache/bazel` output bases or idle Bazel JVMs.
struct ScopedOutputBase {
    path: PathBuf,
    module: PathBuf,
    bazel: PathBuf,
}

impl ScopedOutputBase {
    fn new(root: &Path, tag: &str) -> Self {
        let path = root.join(format!("bazel-output-base-{tag}"));
        fs::create_dir_all(&path).unwrap();
        let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let module = repo.join("rattle");
        let bazel =
            std::env::var_os("RATTLE_EVM_BAZEL").map(PathBuf::from).unwrap_or_else(|| Tool::Bazel.resolve(None));
        Self { path, module, bazel }
    }

    fn as_str(&self) -> &str {
        self.path.to_str().unwrap()
    }
}

impl Drop for ScopedOutputBase {
    fn drop(&mut self) {
        Bazel::new(self.module.clone(), self.bazel.clone()).with_output_base(Some(self.path.clone())).shutdown();
    }
}

fn create_mock_standalone_prefix(root: &Path) -> PathBuf {
    let module = root.join("rattle");
    let rattle = root.join("vendor/rattle/rattle");
    let tc_bin = root.join(".toolchain/bin");
    let bin = root.join("bin");
    let verification = root.join("verification");
    fs::create_dir_all(&module).unwrap();
    fs::create_dir_all(module.join("export")).unwrap();
    fs::create_dir_all(rattle.join("build")).unwrap();
    fs::create_dir_all(&tc_bin).unwrap();
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(&verification).unwrap();

    fs::write(module.join("MODULE.bazel"), "module(name = \"rattle_evm\")\n").unwrap();
    fs::write(module.join("MODULE.bazel.lock"), "{}\n").unwrap();
    fs::write(module.join("BUILD.bazel"), "exports_files([\"defs.bzl\"])\n").unwrap();
    fs::write(module.join("defs.bzl"), "# defs\n").unwrap();
    fs::write(module.join(".bazelrc"), "# rc\n").unwrap();
    fs::write(module.join(".bazelversion"), "9.3.1\n").unwrap();
    fs::write(module.join("COMPILER_HASH"), "178810e5606b0129\n").unwrap();
    fs::write(module.join("setup.bazelrc"), "# setup\n").unwrap();
    fs::write(rattle.join("MODULE.bazel"), "module(name = \"rattle\")\n").unwrap();
    fs::write(rattle.join("build/rattle"), b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(rattle.join("build/rattle"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(rattle.join("build/rattle-evm-revision"), format!("{RATTLE_REVISION}\n")).unwrap();
    fs::write(verification.join("check.sh"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(verification.join("check.sh"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(bin.join("rattle-evm"), b"").unwrap();
    fs::write(tc_bin.join("solc-0.8.30"), b"").unwrap();
    fs::write(tc_bin.join("bazel"), b"").unwrap();
    fs::write(tc_bin.join("anvil"), b"").unwrap();
    fs::write(tc_bin.join("forge"), b"").unwrap();
    module
}

#[test]
fn prefix_auto_discovery_and_rattle_revision_work_without_git() {
    let tmp = tempfile::tempdir().unwrap();
    let prefix = tmp.path().join("standalone-prefix");
    let module = create_mock_standalone_prefix(&prefix);

    // 1. Bazel::rattle_revision reads build/rattle-evm-revision without `.git` when build/rattle is executable.
    let bazel = Bazel::new(module.clone(), PathBuf::from("bazel"));
    assert_eq!(bazel.rattle_revision().as_deref(), Some(RATTLE_REVISION));

    // 2. If build/rattle is not executable (0o644), the stamp is rejected and must NOT fall back to an enclosing repo.
    let rattle_bin = prefix.join("vendor/rattle/rattle/build/rattle");
    fs::set_permissions(&rattle_bin, fs::Permissions::from_mode(0o644)).unwrap();
    assert_eq!(bazel.rattle_revision(), None);
    fs::set_permissions(&rattle_bin, fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(bazel.rattle_revision().as_deref(), Some(RATTLE_REVISION));

    // 3. If rattle-evm-revision is not a valid 40-lowercase-hex SHA, rattle_revision returns None.
    let stamp = prefix.join("vendor/rattle/rattle/build/rattle-evm-revision");
    fs::write(&stamp, "not-a-sha\n").unwrap();
    assert_eq!(bazel.rattle_revision(), None);
    fs::write(&stamp, format!("{RATTLE_REVISION}\n")).unwrap();
    assert_eq!(bazel.rattle_revision().as_deref(), Some(RATTLE_REVISION));

    let exe = prefix.join("bin/rattle-evm");
    for (tc_name, fallback) in [("solc-0.8.30", "solc"), ("bazel", "bazel"), ("anvil", "anvil"), ("forge", "forge")] {
        let got = rattle_evm::tools::resolve_tool_with(None, Some(&exe), tc_name, fallback);
        assert_eq!(got, prefix.join(".toolchain/bin").join(tc_name).canonicalize().unwrap());
    }

    // Verification directory auto-discovers relative to module.
    let ver = project::locate_verification(None, Some(&module)).unwrap();
    assert_eq!(ver, prefix.join("verification").canonicalize().unwrap());
}

/// Spawns a single-request loopback HTTP JSON-RPC stub that replies with `response_json` and returns
/// `(url, handle_returning_request_body)`.
fn spawn_jsonrpc_stub(response_json: String) -> (String, std::thread::JoinHandle<String>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let handle = std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut content_len = 0usize;
        loop {
            let mut line = String::new();
            let n = reader.read_line(&mut line).unwrap();
            if n == 0 || line == "\r\n" || line == "\n" {
                break;
            }
            if let Some((name, val)) = line.split_once(':')
                && name.eq_ignore_ascii_case("content-length")
            {
                content_len = val.trim().parse().unwrap_or(0);
            }
        }
        let mut body = vec![0u8; content_len];
        if content_len > 0 {
            reader.read_exact(&mut body).unwrap();
        }
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            response_json.len(),
            response_json
        );
        stream.write_all(resp.as_bytes()).unwrap();
        String::from_utf8_lossy(&body).into_owned()
    });
    (format!("http://{addr}"), handle)
}

#[test]
fn eth_get_code_handles_empty_odd_hex_rpc_error_uppercase_prefix_and_mixed_case() {
    // 1. Valid bytecode with EIP-55 mixed-case address is normalized to lowercase before sending.
    let (url, h) = spawn_jsonrpc_stub(r#"{"jsonrpc":"2.0","id":1,"result":"0x60016000"}"#.into());
    let mixed = "0xAbCdEf0123456789aBcDeF0123456789AbCdEf01";
    let code = anvil::eth_get_code(&url, mixed).unwrap();
    assert_eq!(code, vec![0x60, 0x01, 0x60, 0x00]);
    let req_body: Value = serde_json::from_str(&h.join().unwrap()).unwrap();
    assert_eq!(req_body["method"], "eth_getCode");
    assert_eq!(req_body["params"][0], mixed.to_ascii_lowercase());

    // 2. Empty deployed bytecode (`0x`) returns an empty Vec.
    let (url, h) = spawn_jsonrpc_stub(r#"{"jsonrpc":"2.0","id":1,"result":"0x"}"#.into());
    assert_eq!(anvil::eth_get_code(&url, "0x1111111111111111111111111111111111111111").unwrap(), Vec::<u8>::new());
    let _ = h.join().unwrap();

    // 3. Odd-length hex response fails cleanly.
    let (url, h) = spawn_jsonrpc_stub(r#"{"jsonrpc":"2.0","id":1,"result":"0x123"}"#.into());
    let err = format!("{:#}", anvil::eth_get_code(&url, "0x1111111111111111111111111111111111111111").unwrap_err());
    assert!(err.contains("invalid hex"), "{err}");
    let _ = h.join().unwrap();

    // 4. JSON-RPC error object fails cleanly.
    let (url, h) =
        spawn_jsonrpc_stub(r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"node error"}}"#.into());
    let err = format!("{:#}", anvil::eth_get_code(&url, "0x1111111111111111111111111111111111111111").unwrap_err());
    assert!(err.contains("eth_getCode failed") && err.contains("node error"), "{err}");
    let _ = h.join().unwrap();

    // 5. Uppercase `0X` prefix is rejected locally before touching the network.
    let err = format!(
        "{:#}",
        anvil::eth_get_code("http://127.0.0.1:1", "0X1111111111111111111111111111111111111111").unwrap_err()
    );
    assert!(err.contains("must start with `0x`"), "{err}");
}

#[test]
fn strict_duplicate_key_json_and_bundle_root_stray_files_are_rejected() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    project::init(&proj, None).unwrap();
    let manifest = ProjectManifest::load(&proj).unwrap();
    let fake_solc = common::fake_solc(tmp.path());

    let export_text = common::text("real-counter");
    let parsed = export::parse(&export_text).unwrap();
    let inputs = project::expected_source_inputs(&proj, &manifest).unwrap();
    let out_root = proj.join(&manifest.out);
    let artifact_dir = artifacts::build(
        &Options {
            export: &parsed,
            export_bytes: export_text.as_bytes(),
            out_root: &out_root,
            solc: &fake_solc,
            profile: Profile::Default,
            proof: json!({ "status": artifacts::PROVED }),
            inputs: inputs.clone(),
        },
        None,
    )
    .unwrap()
    .dir;

    // 1. Duplicate key in build.json is rejected by read_verified and inspect_artifacts_with_profile.
    let dup_dir = tmp.path().join("dup-build");
    copy_dir_flat(&artifact_dir, &dup_dir);
    let raw = fs::read_to_string(dup_dir.join("build.json")).unwrap();
    let dup = raw.replacen("\"schema\":", "\"schema\": \"rattle-evm.build/2\", \"schema\":", 1);
    fs::write(dup_dir.join("build.json"), dup).unwrap();
    let err = format!("{:#}", artifacts::read_verified(&dup_dir).unwrap_err());
    assert!(err.contains("duplicate"), "{err}");
    let st = project::inspect_artifacts_with_profile(&dup_dir, &inputs, &project::staged_package("counter"), None);
    assert_eq!(st.status, Freshness::Stale);
    assert!(!st.preserved);

    // 2. Stray file in portable evidence bundle root fails Claim 1 with DIGEST_MISMATCH.
    let bundle_dir = tmp.path().join("bundle");
    verify::package_evidence(&verify::EvidenceOptions {
        project_dir: &proj,
        build_out_root: None,
        bundle_dir: &bundle_dir,
        profile: Profile::Default,
        solc: &fake_solc,
    })
    .unwrap();
    fs::write(bundle_dir.join("stray-root.txt"), b"unexpected").unwrap();
    let rep = assert_verify_fails(
        &proj,
        &bundle_dir,
        &["--skip-lean", "--bazel", "/nonexistent/bazel", "--solc", fake_solc.to_str().unwrap()],
    );
    assert_eq!(rep["claims"]["artifact_integrity"]["status"], "fail");
    assert_eq!(rep["claims"]["artifact_integrity"]["code"], "DIGEST_MISMATCH");

    // 3. Duplicate key in evidence.json fails evidence loading cleanly.
    fs::remove_file(bundle_dir.join("stray-root.txt")).unwrap();
    let raw_ev = fs::read_to_string(bundle_dir.join("evidence.json")).unwrap();
    let dup_ev = raw_ev.replacen("\"schema\":", "\"schema\": \"rattle-evm.portable-evidence/1\", \"schema\":", 1);
    fs::write(bundle_dir.join("evidence.json"), dup_ev).unwrap();
    let out = run_verify_json(
        &proj,
        &bundle_dir,
        &["--skip-lean", "--bazel", "/nonexistent/bazel", "--solc", fake_solc.to_str().unwrap()],
    );
    assert_ne!(out.status.code(), Some(0));
    let stderr_or_json = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(stderr_or_json.contains("duplicate"), "{stderr_or_json}");
}

#[test]
fn per_project_workspace_overlay_isolates_same_name_projects_and_keeps_deterministic_packages() {
    let tmp = tempfile::tempdir().unwrap();
    let prefix = tmp.path().join("prefix");
    let canonical_module = create_mock_standalone_prefix(&prefix);

    let proj_a = tmp.path().join("proj-a");
    let proj_b = tmp.path().join("proj-b");
    project::init(&proj_a, Some("my_counter")).unwrap();
    project::init(&proj_b, Some("my_counter")).unwrap();
    fs::write(
        proj_a.join("src/lib.rt"),
        "#[total]\npub fn increment(x: u8) -> u8 requires { x < 239 } ensures { result ≡ x + 17 } { x + 17 }\n",
    )
    .unwrap();
    fs::write(
        proj_b.join("src/lib.rt"),
        "#[total]\npub fn increment(x: u8) -> u8 requires { x < 240 } ensures { result ≡ x + 16 } { x + 16 }\n",
    )
    .unwrap();

    let ws_a = project::overlay_workspace_dir(&proj_a);
    let ws_b = project::overlay_workspace_dir(&proj_b);
    let mod_a = project::prepare_workspace_overlay(&ws_a, &canonical_module).unwrap();
    let mod_b = project::prepare_workspace_overlay(&ws_b, &canonical_module).unwrap();

    // Symlinks point to canonical module & vendor, while gen/ is private per project.
    assert_eq!(fs::read_link(ws_a.join("vendor")).unwrap(), prefix.join("vendor").canonicalize().unwrap());
    assert_eq!(
        fs::read_link(mod_a.join("MODULE.bazel")).unwrap(),
        canonical_module.join("MODULE.bazel").canonicalize().unwrap()
    );
    assert_eq!(fs::read_link(mod_a.join("export")).unwrap(), canonical_module.join("export").canonicalize().unwrap());
    assert!(mod_a.join("gen").is_dir() && !mod_a.join("gen").symlink_metadata().unwrap().file_type().is_symlink());
    assert!(!canonical_module.join("gen").exists(), "canonical module must stay clean");

    let staged_a = project::stage(&proj_a, &ProjectManifest::load(&proj_a).unwrap(), &mod_a, false).unwrap();
    let staged_b = project::stage(&proj_b, &ProjectManifest::load(&proj_b).unwrap(), &mod_b, false).unwrap();

    // Both projects get the identical deterministic Bazel package label `gen/project/my_counter`!
    assert_eq!(staged_a.krate.package, "gen/project/my_counter");
    assert_eq!(staged_b.krate.package, "gen/project/my_counter");
    // Yet their staged files are completely isolated on disk!
    assert!(fs::read_to_string(staged_a.krate.dir.join("src/lib.rt")).unwrap().contains("x + 17"));
    assert!(fs::read_to_string(staged_b.krate.dir.join("src/lib.rt")).unwrap().contains("x + 16"));
}

#[test]
fn stale_detection_flags_profile_mismatch_broken_manifest_stray_files_and_mir_export_mismatch() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = tmp.path().join("counter");
    project::init(&proj, None).unwrap();
    let manifest = ProjectManifest::load(&proj).unwrap();
    let fake_solc = common::fake_solc(tmp.path());

    // Publish a valid `default`-profile proved build matching `proj`.
    let export_text = common::text("real-counter");
    let parsed = export::parse(&export_text).unwrap();
    let inputs = project::expected_source_inputs(&proj, &manifest).unwrap();
    let out_root = proj.join(&manifest.out);
    let artifact_dir = artifacts::build(
        &Options {
            export: &parsed,
            export_bytes: export_text.as_bytes(),
            out_root: &out_root,
            solc: &fake_solc,
            profile: Profile::Default,
            proof: json!({ "status": artifacts::PROVED }),
            inputs: inputs.clone(),
        },
        None,
    )
    .unwrap()
    .dir;

    let pkg = project::staged_package(&manifest.name);

    // 1. Default profile is current; optimized profile is stale with `"profile"` and preserved == true.
    let s_def = project::inspect_artifacts_with_profile(&artifact_dir, &inputs, &pkg, Some(Profile::Default));
    assert_eq!(s_def.status, Freshness::Current);
    assert!(s_def.preserved);

    let s_opt = project::inspect_artifacts_with_profile(&artifact_dir, &inputs, &pkg, Some(Profile::Optimized));
    assert_eq!(s_opt.status, Freshness::Stale);
    assert_eq!(s_opt.changed_inputs, vec!["profile"]);
    assert!(s_opt.preserved);

    // CLI `status --profile optimized` also reports stale with `"profile"`.
    let cli_opt =
        cli().args(["status", proj.to_str().unwrap(), "--profile", "optimized", "--format", "json"]).output().unwrap();
    assert_eq!(cli_opt.status.code(), Some(0));
    let body = parse_json(&cli_opt);
    assert_eq!(body["artifacts"]["status"], "stale");
    assert_eq!(body["artifacts"]["preserved"], true);
    assert_eq!(body["artifacts"]["changed_inputs"], json!(["profile"]));

    // 2. Stray file in `out/counter/` marks artifacts stale with preserved == false.
    let stray = artifact_dir.join("notes.txt");
    fs::write(&stray, b"stray").unwrap();
    let s_stray = project::inspect_artifacts_with_profile(&artifact_dir, &inputs, &pkg, Some(Profile::Default));
    assert_eq!(s_stray.status, Freshness::Stale);
    assert!(!s_stray.preserved);
    assert_eq!(s_stray.changed_inputs, vec!["notes.txt"]);
    fs::remove_file(&stray).unwrap();

    // 3. Mismatched `inputs.mir_export` vs `outputs["mir.txt"]` marks stale with preserved == false.
    let orig_build_json = fs::read(artifact_dir.join("build.json")).unwrap();
    edit_json_file(&artifact_dir.join("build.json"), |edited| {
        edited["inputs"]["mir_export"]["sha256"] = json!("0".repeat(64));
    });
    let s_mir = project::inspect_artifacts_with_profile(&artifact_dir, &inputs, &pkg, Some(Profile::Default));
    assert_eq!(s_mir.status, Freshness::Stale);
    assert!(!s_mir.preserved);
    assert!(s_mir.changed_inputs.contains(&"mir.txt".to_owned()));
    fs::write(artifact_dir.join("build.json"), &orig_build_json).unwrap();

    // 4. Broken `rattle-evm.json` (both invalid JSON and invalid manifest field):
    //    `rattle-evm status` and failed `rattle-evm build` still report the preserved build as `stale`!
    let orig_manifest = fs::read(proj.join("rattle-evm.json")).unwrap();
    for broken in [
        "{ \"schema\": \"rattle-evm.project/1\", \"name\": \"counter\", BROKEN",
        r#"{"schema":"rattle-evm.project/1","name":"BadName","functions":["increment"]}"#,
    ] {
        fs::write(proj.join("rattle-evm.json"), broken).unwrap();
        let st = cli().args(["status", proj.to_str().unwrap(), "--format", "json"]).output().unwrap();
        assert_eq!(st.status.code(), Some(0), "broken={broken}");
        let body = parse_json(&st);
        assert_eq!(body["artifacts"]["status"], "stale", "broken={broken}");
        assert_eq!(body["artifacts"]["preserved"], true, "broken={broken}");
        assert_eq!(body["artifacts"]["proof_status"], "proved", "broken={broken}");
        assert_eq!(body["artifacts"]["changed_inputs"], json!(["rattle-evm.json"]), "broken={broken}");

        let bld = cli()
            .args(["build", proj.to_str().unwrap(), "--bazel", "/nonexistent/bazel", "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(bld.status.code(), Some(4), "broken={broken}");
        let bbody = parse_json(&bld);
        assert_eq!(bbody["artifacts"]["status"], "stale", "broken={broken}");
        assert_eq!(bbody["artifacts"]["preserved"], true, "broken={broken}");
        assert_eq!(bbody["artifacts"]["changed_inputs"], json!(["rattle-evm.json"]), "broken={broken}");
    }
    fs::write(proj.join("rattle-evm.json"), orig_manifest).unwrap();
}

#[test]
fn mir_to_lean_term_renders_u8_u16_and_returns_none_for_multi_function_or_word_plans() {
    let u8_text = common::text("real-counter");
    let u8_export = export::parse(&u8_text).unwrap();
    let tr8 = verify::render_lean_mir_term(&u8_export, &u8_text).expect("real-counter renders");
    assert_eq!(tr8.op_map.len(), 2);
    assert_eq!(
        tr8.term,
        "{ ty := .u8, ops := [.assignBin 1 .addStrict .u8 (.copy 0) (.const .u8 1), .ret (.copy 1)] }"
    );

    let u16_text = common::text("arithmetic/real-quote");
    let u16_export = export::parse(&u16_text).unwrap();
    let tr16 = verify::render_lean_mir_term(&u16_export, &u16_text).expect("real-quote renders");
    assert_eq!(tr16.op_map.len(), 6);
    assert!(tr16.term.starts_with("{ ty := .u16, ops := ["));
    assert!(tr16.term.contains(".cond (.copy 2)"));
    assert!(tr16.term.contains(".assignBin 1 .mulStrict .u16"));

    // Multi-function export (`steps.txt`) returns None.
    let multi_text = common::text("steps");
    let multi_export = export::parse(&multi_text).unwrap();
    assert!(verify::render_lean_mir_term(&multi_export, &multi_text).is_none());
}

// ============================================================================
// Ignored end-to-end tests:
// 1. `rfc0026_two_version_table_contracts_on_anvil`: needs ONLY pinned `solc` + `anvil` (`anvil.yml`).
// 2. `concurrent_same_name_projects_match_isolated_builds` and
//    `independent_verify_catches_all_five_substitutions_and_two_version_anvil_deployment`:
//    exercise full Rattle + Bazel + Lean (`verification/check.sh`) + Anvil when bootstrapped Rattle is
//    present, and skip gracefully under `--evm-only` CI (`anvil.yml`) where Bazel/Rattle are absent.
// ============================================================================

fn has_full_rattle_and_lean() -> bool {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let rattle_bin = repo.join("vendor/rattle/rattle/build/rattle");
    let bazel_ok = std::env::var_os("RATTLE_EVM_BAZEL")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join(".toolchain/bin/bazel"))
        .is_file();
    let lean_ok = repo.join(".toolchain/lean/bin/lake").is_file() || repo.join(".toolchain/elan/bin/lake").is_file();
    rattle_bin.is_file() && bazel_ok && lean_ok
}

#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn rfc0026_two_version_table_contracts_and_eth_get_code_on_anvil() {
    use num_bigint::BigUint;
    use rattle_evm::codegen;
    use rattle_evm::codegen::yul::object_name;
    use rattle_evm::mir::validate::validate_export;
    use rattle_evm::tools::anvil::{self, Outcome};
    use rattle_evm::tools::solc;
    use rattle_evm::word::to_word;
    use rattle_evm::wrapper::Wrapper;

    let (solc_bin, anvil_bin) = common::tools();
    let node = Node::start_without_tracing(&anvil_bin).unwrap();

    let encode_u = |sel: [u8; 4], x: u64| -> Vec<u8> {
        let mut cd = Vec::with_capacity(36);
        cd.extend_from_slice(&sel);
        cd.extend_from_slice(&to_word(&BigUint::from(x)));
        cd
    };
    let word_bytes = |x: u64| -> Vec<u8> { to_word(&BigUint::from(x)).to_vec() };

    let compile_mir = |mir_text: &str, wrapper_json: Option<&str>| -> ([u8; 4], solc::Compiled) {
        let parsed = export::parse(mir_text).unwrap();
        validate_export(&parsed).unwrap();
        let wrap = wrapper_json.map(|s| Wrapper::parse(s.as_bytes()).unwrap());
        let (abi, yul) = codegen::contract(&parsed, wrap.as_ref()).unwrap();
        let sel = abi.functions[0].selector();
        let yul_name = format!("{}.yul", parsed.crate_name);
        let obj = object_name(&parsed.crate_name);
        let compiled = solc::compile(&solc_bin, &yul_name, &obj, &yul, Profile::Default).unwrap();
        (sel, compiled)
    };

    // --- Row 1: Pure checked u8 addition `x + 17` vs `x + 16` ---
    let u8_mir = |k: u8| {
        format!(
            "rattle-evm-mir 2\nadapter rattle-evm-export 0.2.0\ncompiler 178810e5606b0129\n\
             limits max-type-depth 128\ncrate u8_demo\ntarget //gen/project/u8_demo:u8_demo\n\
             functions 1\nfunction {} u8_demo::add_step\ngenerics 0 0\nentry start\n\
             params 1 u8\nresult u8\nlocals 2\nlocal 0 param u8\nlocal 1 var u8\nops 2\n\
             op 0 assign 1 binary add strict u8 copy 0 const u8 {k}\nop 1 return copy 1\nend\n",
            rattle_evm::mir::ir::item_id(&["u8_demo", "add_step"])
        )
    };
    let (sel_u8, comp_u8_17) = compile_mir(&u8_mir(17), None);
    let (_, comp_u8_16) = compile_mir(&u8_mir(16), None);
    let (addr_u8_17, _) = node.deploy(&comp_u8_17.creation).unwrap();
    let (addr_u8_16, _) = node.deploy(&comp_u8_16.creation).unwrap();

    assert_eq!(node.call(&addr_u8_17, &encode_u(sel_u8, 238), 0).unwrap(), Outcome::Returned(word_bytes(255)));
    assert_eq!(node.call(&addr_u8_17, &encode_u(sel_u8, 239), 0).unwrap(), Outcome::Reverted(vec![]));
    assert_eq!(node.call(&addr_u8_16, &encode_u(sel_u8, 239), 0).unwrap(), Outcome::Returned(word_bytes(255)));
    assert_eq!(node.call(&addr_u8_16, &encode_u(sel_u8, 240), 0).unwrap(), Outcome::Reverted(vec![]));

    // Live `eth_get_code` (including EIP-55-style mixed-case address) distinguishes v1 vs v2 bytes!
    let mixed_addr = mixed_case_address(&addr_u8_17);
    let live_17 = anvil::eth_get_code(node.url(), &mixed_addr).unwrap();
    let live_16 = anvil::eth_get_code(node.url(), &addr_u8_16).unwrap();
    assert_eq!(live_17, comp_u8_17.runtime);
    assert_eq!(live_16, comp_u8_16.runtime);
    assert_ne!(live_17, live_16);

    // --- Row 2: Piecewise u16 `x < T ? x + 3 : (x - T) * 5` for T = 7 vs T = 8 ---
    let u16_mir = |t: u16| {
        format!(
            "rattle-evm-mir 3\nadapter rattle-evm-export 0.3.0\ncompiler 178810e5606b0129\n\
             limits max-type-depth 128\ncrate pw_demo\ntarget //gen/project/pw_demo:pw_demo\n\
             functions 1\nfunction {} pw_demo::quote_rule\ngenerics 0 0\nentry start\n\
             params 1 u16\nresult u16\nlocals 4\nlocal 0 param u16\nlocal 1 var u16\n\
             local 2 var bool\nlocal 3 var u16\nops 3 6\n\
             op 0 assign 2 binary lt - u16 copy 0 const u16 {t}\n\
             op 1 cond copy 2 then 1 else 2\n\
             op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 3\n\
             op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 {t}\n\
             op 1.else.1 assign 1 binary mul strict u16 copy 3 const u16 5\n\
             op 2 return copy 1\nend\n",
            rattle_evm::mir::ir::item_id(&["pw_demo", "quote_rule"])
        )
    };
    let (sel_pw, comp_pw_7) = compile_mir(&u16_mir(7), None);
    let (_, comp_pw_8) = compile_mir(&u16_mir(8), None);
    let (addr_pw_7, _) = node.deploy(&comp_pw_7.creation).unwrap();
    let (addr_pw_8, _) = node.deploy(&comp_pw_8.creation).unwrap();

    assert_eq!(node.call(&addr_pw_7, &encode_u(sel_pw, 6), 0).unwrap(), Outcome::Returned(word_bytes(9)));
    assert_eq!(node.call(&addr_pw_7, &encode_u(sel_pw, 7), 0).unwrap(), Outcome::Returned(word_bytes(0)));
    assert_eq!(node.call(&addr_pw_7, &encode_u(sel_pw, 13_114), 0).unwrap(), Outcome::Returned(word_bytes(65_535)));
    assert_eq!(node.call(&addr_pw_7, &encode_u(sel_pw, 13_115), 0).unwrap(), Outcome::Reverted(vec![]));

    assert_eq!(node.call(&addr_pw_8, &encode_u(sel_pw, 7), 0).unwrap(), Outcome::Returned(word_bytes(10)));
    assert_eq!(node.call(&addr_pw_8, &encode_u(sel_pw, 8), 0).unwrap(), Outcome::Returned(word_bytes(0)));
    assert_eq!(node.call(&addr_pw_8, &encode_u(sel_pw, 13_115), 0).unwrap(), Outcome::Returned(word_bytes(65_535)));
    assert_eq!(node.call(&addr_pw_8, &encode_u(sel_pw, 13_116), 0).unwrap(), Outcome::Reverted(vec![]));

    // --- Row 3: Stored counter with step 17 vs step 16 ---
    let stored_wrap = r#"{"version":1,"kind":"stored-counter","step":"add_step","slot":0}"#;
    let (_, comp_st_17) = compile_mir(&u8_mir(17), Some(stored_wrap));
    let (_, comp_st_16) = compile_mir(&u8_mir(16), Some(stored_wrap));
    let (addr_st_17, _) = node.deploy(&comp_st_17.creation).unwrap();
    let (addr_st_16, _) = node.deploy(&comp_st_16.creation).unwrap();
    let get_sel = [0x6d, 0x4c, 0xe6, 0x3c];
    let inc_sel = [0xd0, 0x9d, 0xe0, 0x8a];

    for _ in 0..15 {
        assert!(node.transact(&addr_st_17, &inc_sel, 0).unwrap().success);
        assert!(node.transact(&addr_st_16, &inc_sel, 0).unwrap().success);
    }
    assert_eq!(node.call(&addr_st_17, &get_sel, 0).unwrap(), Outcome::Returned(word_bytes(255)));
    assert_eq!(node.call(&addr_st_16, &get_sel, 0).unwrap(), Outcome::Returned(word_bytes(240)));

    // 16th update reverts and leaves 255 / 240 intact.
    assert!(!node.transact(&addr_st_17, &inc_sel, 0).unwrap().success);
    assert!(!node.transact(&addr_st_16, &inc_sel, 0).unwrap().success);
    assert_eq!(node.call(&addr_st_17, &get_sel, 0).unwrap(), Outcome::Returned(word_bytes(255)));
    assert_eq!(node.call(&addr_st_16, &get_sel, 0).unwrap(), Outcome::Returned(word_bytes(240)));
}

fn write_u8_add_project(dir: &Path, name: &str, k: u8) {
    project::init(dir, Some(name)).unwrap();
    let max_lt = 256u16 - u16::from(k);
    let src = format!(
        "//! Checked u8 addition by {k}.\n\n\
         #[total]\n\
         pub fn increment(x: u8) -> u8\n\
             requires {{ x < {max_lt} }}\n\
             ensures {{ result ≡ x + {k} }}\n\
         {{\n\
             x + {k}\n\
         }}\n"
    );
    fs::write(dir.join("src/lib.rt"), src).unwrap();
    fs::write(dir.join("ORACLE"), format!("increment add {k}\n")).unwrap();
}

fn reseal_manifest_outputs(artifact_dir: &Path) {
    let mut manifest: Value = serde_json::from_slice(&fs::read(artifact_dir.join("build.json")).unwrap()).unwrap();
    let keys: Vec<String> = manifest["outputs"].as_object().unwrap().keys().cloned().collect();
    for key in keys {
        let bytes = fs::read(artifact_dir.join(&key)).unwrap();
        let sha = sha256_hex(&bytes);
        manifest["outputs"][&key] = json!({ "sha256": sha });
        if key == "mir.txt" {
            manifest["inputs"]["mir_export"] = json!({ "sha256": sha });
        }
        if key == "EVM.json" {
            manifest["inputs"]["EVM.json"] = json!({ "sha256": sha });
        }
    }
    fs::write(artifact_dir.join("build.json"), artifacts::pretty(&manifest)).unwrap();
}

fn copy_dir_flat(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file() {
            fs::copy(entry.path(), dst.join(entry.file_name())).unwrap();
        }
    }
}

#[test]
#[ignore = "needs pinned Rattle, Bazel, Lean, solc, and Anvil (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
fn concurrent_same_name_projects_match_isolated_builds() {
    if !has_full_rattle_and_lean() {
        eprintln!(
            "skipping concurrent_same_name_projects_match_isolated_builds: bootstrapped Rattle/Bazel/Lean not present (--evm-only environment)"
        );
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let base_iso_a = ScopedOutputBase::new(tmp.path(), "iso-a");
    let base_iso_b = ScopedOutputBase::new(tmp.path(), "iso-b");
    let base_conc_a = ScopedOutputBase::new(tmp.path(), "conc-a");
    let base_conc_b = ScopedOutputBase::new(tmp.path(), "conc-b");

    let iso_a = tmp.path().join("iso-a");
    let iso_b = tmp.path().join("iso-b");
    let conc_a = tmp.path().join("conc-a");
    let conc_b = tmp.path().join("conc-b");

    write_u8_add_project(&iso_a, "my_counter", 17);
    write_u8_add_project(&iso_b, "my_counter", 16);
    write_u8_add_project(&conc_a, "my_counter", 17);
    write_u8_add_project(&conc_b, "my_counter", 16);

    // 1. Isolated sequential builds.
    for (dir, base) in [(&iso_a, &base_iso_a), (&iso_b, &base_iso_b)] {
        let out = Command::new(BIN)
            .args(["build", dir.to_str().unwrap(), "--bazel-output-base", base.as_str()])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "isolated build {} failed:\nstdout:\n{}\nstderr:\n{}",
            dir.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Concurrent builds of two separate projects sharing the exact same crate name `my_counter`.
    let (out_a, out_b) = std::thread::scope(|s| {
        let ha = s.spawn(|| {
            Command::new(BIN)
                .args(["build", conc_a.to_str().unwrap(), "--bazel-output-base", base_conc_a.as_str()])
                .output()
                .unwrap()
        });
        let hb = s.spawn(|| {
            Command::new(BIN)
                .args(["build", conc_b.to_str().unwrap(), "--bazel-output-base", base_conc_b.as_str()])
                .output()
                .unwrap()
        });
        (ha.join().unwrap(), hb.join().unwrap())
    });
    assert!(out_a.status.success(), "concurrent build A failed:\n{}", String::from_utf8_lossy(&out_a.stderr));
    assert!(out_b.status.success(), "concurrent build B failed:\n{}", String::from_utf8_lossy(&out_b.stderr));

    // 3. Artifacts must be byte-for-byte identical to isolated builds and distinct from each other.
    let snap_iso_a = snapshot_dir(&iso_a.join("out/my_counter"));
    let snap_iso_b = snapshot_dir(&iso_b.join("out/my_counter"));
    let snap_conc_a = snapshot_dir(&conc_a.join("out/my_counter"));
    let snap_conc_b = snapshot_dir(&conc_b.join("out/my_counter"));

    assert_eq!(snap_conc_a, snap_iso_a, "concurrent build A drifted from isolated build A");
    assert_eq!(snap_conc_b, snap_iso_b, "concurrent build B drifted from isolated build B");
    assert_ne!(snap_conc_a["runtime.hex"], snap_conc_b["runtime.hex"], "x+17 and x+16 runtimes must differ");
}

#[test]
#[ignore = "needs pinned Rattle, Bazel, Lean, solc, and Anvil (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
fn independent_verify_catches_all_five_substitutions_and_two_version_anvil_deployment() {
    if !has_full_rattle_and_lean() {
        eprintln!(
            "skipping independent_verify_catches_all_five_substitutions_and_two_version_anvil_deployment: bootstrapped Rattle/Bazel/Lean not present (--evm-only environment)"
        );
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let build_base_v1 = ScopedOutputBase::new(tmp.path(), "build-v1");
    let build_base_v2 = ScopedOutputBase::new(tmp.path(), "build-v2");
    let verify_base = ScopedOutputBase::new(tmp.path(), "verify");

    let v1_proj = tmp.path().join("v1");
    let v2_proj = tmp.path().join("v2");
    write_u8_add_project(&v1_proj, "my_counter", 17);
    write_u8_add_project(&v2_proj, "my_counter", 16);

    // Build v1 (default), v1 (optimized), and v2 (default).
    for (dir, profile, out_opt, base) in [
        (&v1_proj, "default", None, &build_base_v1),
        (&v1_proj, "optimized", Some(tmp.path().join("v1-opt-out")), &build_base_v1),
        (&v2_proj, "default", None, &build_base_v2),
    ] {
        let mut cmd = Command::new(BIN);
        cmd.args(["build", dir.to_str().unwrap(), "--profile", profile, "--bazel-output-base", base.as_str()]);
        if let Some(ref o) = out_opt {
            cmd.args(["--out", o.to_str().unwrap()]);
        }
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "build {} ({profile}) failed:\n{}",
            dir.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Package v1 portable evidence bundle and check zero absolute paths inside evidence.json.
    let v1_bundle = tmp.path().join("v1-evidence");
    let ev_out = Command::new(BIN)
        .args(["evidence", v1_proj.to_str().unwrap(), "--out", v1_bundle.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert_eq!(ev_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&ev_out.stderr));
    let ev_text = fs::read_to_string(v1_bundle.join("evidence.json")).unwrap();
    assert!(!ev_text.contains(tmp.path().to_str().unwrap()), "evidence.json must contain zero absolute paths");
    let ev_json: Value = serde_json::from_str(&ev_text).unwrap();
    assert_eq!(ev_json["schema"], EVIDENCE_SCHEMA);
    assert!(ev_json["identities"]["program"]["lean_mir_term"].as_str().unwrap().contains(".const .u8 17"));

    // Start one disposable Anvil node and deploy BOTH v1 and v2.
    let (_solc, anvil) = common::tools();
    let node = Node::start_without_tracing(&anvil).unwrap();
    let read_hex = |p: &Path| hex::decode(fs::read_to_string(p).unwrap().trim().trim_start_matches("0x")).unwrap();
    let (v1_addr, _) = node.deploy(&read_hex(&v1_proj.join("out/my_counter/creation.hex"))).unwrap();
    let (v2_addr, _) = node.deploy(&read_hex(&v2_proj.join("out/my_counter/creation.hex"))).unwrap();

    // Baseline: v1 evidence verified against v1 sources AND live v1 deployment passes every checked claim!
    // Also exercise EIP-55-style mixed-case hex digits in `--address`.
    let v1_addr_mixed = mixed_case_address(&v1_addr);
    let ok_report = tmp.path().join("baseline-report.json");
    let base_out = run_verify_json(
        &v1_proj,
        &v1_bundle,
        &[
            "--rpc-url",
            node.url(),
            "--address",
            &v1_addr_mixed,
            "--require-lean-proof",
            "--no-cache",
            "--out",
            ok_report.to_str().unwrap(),
        ],
    );
    assert_eq!(base_out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&base_out.stderr));
    let base_json: Value = serde_json::from_slice(&fs::read(&ok_report).unwrap()).unwrap();
    assert_eq!(base_json["schema"], VERIFICATION_SCHEMA);
    assert_eq!(base_json["verdict"], "pass");
    for claim in [
        "artifact_integrity",
        "source_proof",
        "verdict_mir_correspondence",
        "guard_proof",
        "artifact_reproduction",
        "lean_runtime_proof",
        "deployment_check",
    ] {
        assert_eq!(base_json["claims"][claim]["status"], "pass", "baseline claim {claim}");
    }
    assert_eq!(base_json["claims"]["verdict_mir_correspondence"]["details"]["lean_report_mir_term_exact_match"], true);
    assert_eq!(base_json["claims"]["lean_runtime_proof"]["details"]["theorem"], "AutoProof.runtime_correct");

    // Substitution 1: Stale MIR (replace v1 mir.txt with v2 mir.txt + refresh hashes).
    let stale_mir_dir = tmp.path().join("sub-stale-mir");
    copy_dir_flat(&v1_proj.join("out/my_counter"), &stale_mir_dir);
    fs::copy(v2_proj.join("out/my_counter/mir.txt"), stale_mir_dir.join("mir.txt")).unwrap();
    reseal_manifest_outputs(&stale_mir_dir);
    let rep =
        assert_verify_fails(&v1_proj, &stale_mir_dir, &["--skip-lean", "--bazel-output-base", verify_base.as_str()]);
    assert_eq!(rep["claims"]["artifact_integrity"]["status"], "pass");
    assert_eq!(rep["claims"]["verdict_mir_correspondence"]["status"], "fail");
    assert_eq!(rep["claims"]["verdict_mir_correspondence"]["code"], "STALE_MIR");

    // Substitution 2: Changed guard (mutate build.json proof.guard.functions requires_max 238 -> 239).
    let bad_guard_dir = tmp.path().join("sub-changed-guard");
    copy_dir_flat(&v1_proj.join("out/my_counter"), &bad_guard_dir);
    edit_json_file(&bad_guard_dir.join("build.json"), |m| {
        m["proof"]["guard"]["functions"][0]["requires_max"] = json!("239");
    });
    let rep =
        assert_verify_fails(&v1_proj, &bad_guard_dir, &["--skip-lean", "--bazel-output-base", verify_base.as_str()]);
    assert_eq!(rep["claims"]["guard_proof"]["status"], "fail");
    assert_eq!(rep["claims"]["guard_proof"]["code"], "GUARD_MISMATCH");

    // Substitution 3: Exchanged valid runtimes (v1 artifacts with v2's valid runtime.hex + refreshed hashes).
    let swap_rt_dir = tmp.path().join("sub-exchanged-runtime");
    copy_dir_flat(&v1_proj.join("out/my_counter"), &swap_rt_dir);
    fs::copy(v2_proj.join("out/my_counter/runtime.hex"), swap_rt_dir.join("runtime.hex")).unwrap();
    reseal_manifest_outputs(&swap_rt_dir);
    let rep =
        assert_verify_fails(&v1_proj, &swap_rt_dir, &["--skip-lean", "--bazel-output-base", verify_base.as_str()]);
    assert_eq!(rep["claims"]["artifact_integrity"]["status"], "pass");
    assert_eq!(rep["claims"]["source_proof"]["status"], "pass");
    assert_eq!(rep["claims"]["verdict_mir_correspondence"]["status"], "pass");
    assert_eq!(rep["claims"]["guard_proof"]["status"], "pass");
    assert_eq!(rep["claims"]["artifact_reproduction"]["status"], "fail");
    assert_eq!(rep["claims"]["artifact_reproduction"]["code"], "RUNTIME_REPRODUCTION_MISMATCH");

    // Substitution 4: Mislabeled profile (v1 optimized artifacts relabeled as `default` in build.json).
    let bad_prof_dir = tmp.path().join("sub-mislabeled-profile");
    copy_dir_flat(&tmp.path().join("v1-opt-out/my_counter"), &bad_prof_dir);
    edit_json_file(&bad_prof_dir.join("build.json"), |m| {
        m["evm"] = artifacts::evm(Profile::Default);
    });
    let rep =
        assert_verify_fails(&v1_proj, &bad_prof_dir, &["--skip-lean", "--bazel-output-base", verify_base.as_str()]);
    assert_eq!(rep["claims"]["artifact_integrity"]["status"], "pass");
    assert_eq!(rep["claims"]["source_proof"]["status"], "pass");
    assert_eq!(rep["claims"]["verdict_mir_correspondence"]["status"], "pass");
    assert_eq!(rep["claims"]["guard_proof"]["status"], "pass");
    assert_eq!(rep["claims"]["artifact_reproduction"]["status"], "fail");
    assert_eq!(rep["claims"]["artifact_reproduction"]["code"], "PROFILE_MISMATCH");

    // Substitution 5: Two-version live Anvil deployment test (RFC 0026):
    // v2 (`x + 16`) is deployed on Anvil, while v1's completely unmodified, valid portable evidence is submitted!
    let rep = assert_verify_fails(
        &v1_proj,
        &v1_bundle,
        &[
            "--rpc-url",
            node.url(),
            "--address",
            &v2_addr,
            "--require-lean-proof",
            "--bazel-output-base",
            verify_base.as_str(),
        ],
    );
    for claim in [
        "artifact_integrity",
        "source_proof",
        "verdict_mir_correspondence",
        "guard_proof",
        "artifact_reproduction",
        "lean_runtime_proof",
    ] {
        assert_eq!(rep["claims"][claim]["status"], "pass", "v1 claim {claim} must pass");
    }
    assert_eq!(rep["claims"]["deployment_check"]["status"], "fail");
    assert_eq!(rep["claims"]["deployment_check"]["code"], "DEPLOYMENT_CODE_MISMATCH");
    assert!(rep["claims"]["deployment_check"]["details"]["first_diff_offset"].is_u64());
    assert_ne!(
        rep["claims"]["deployment_check"]["details"]["expected_runtime_bytes_sha256"],
        rep["claims"]["deployment_check"]["details"]["observed_deployed_bytes_sha256"]
    );

    // Unsupported profile/family without `--require-lean-proof` reports `lean_runtime_proof` as `unchecked` (never conferring a proof!).
    let opt_unproved = run_verify_json(
        &v1_proj,
        &tmp.path().join("v1-opt-out/my_counter"),
        &["--bazel-output-base", verify_base.as_str()],
    );
    assert_eq!(opt_unproved.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&opt_unproved.stderr));
    let opt_env = parse_json(&opt_unproved);
    assert_eq!(opt_env["ok"], true);
    assert_eq!(opt_env["verification_layer"]["lean_proof"], "unchecked");
    let opt_rep = &opt_env["result"];
    assert_eq!(opt_rep["verdict"], "pass");
    assert_eq!(opt_rep["claims"]["lean_runtime_proof"]["status"], "unchecked");
    assert_eq!(opt_rep["claims"]["lean_runtime_proof"]["code"], "PROFILE_NOT_PROVED");
}

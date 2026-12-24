//! RFC 0022: differential testing across generated programs, independent evaluation, shrinking,
//! self-contained reproducers, and local Anvil execution.

mod common;

use std::collections::HashSet;
use std::path::Path;
use std::process::Command;

use num_bigint::BigUint;

use barchan::codegen;
use barchan::codegen::yul::object_name;
use barchan::diff::emit::emit_mir;
use barchan::diff::exec::{DisagreementKind, Fault, Layer, SYNTHETIC_COMPILER_HASH, check_program};
use barchan::diff::r#gen::{InputMode, Rng, generate_program, rename_program};
use barchan::diff::repro::{REPRO_SCHEMA, Reproducer, replay};
use barchan::diff::spec::{SpecInput, SpecOutcome, SpecProgram, distinguishing_cases};
use barchan::diff::{self, CampaignConfig};
use barchan::mir::analysis::{Domain, domain};
use barchan::mir::export::{self, Export};
use barchan::mir::interp::{interpret, interpret_all};
use barchan::mir::validate::validate_export;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc;
use barchan::word::to_word;
use barchan::wrapper::Wrapper;

fn parse_and_validate(prog: &SpecProgram, crate_name: &str) -> (Export, Option<Wrapper>) {
    let emitted = emit_mir(prog, crate_name, SYNTHETIC_COMPILER_HASH).expect("emit_mir");
    let parsed = export::parse(&emitted.mir_text).expect("export::parse");
    validate_export(&parsed).expect("validate_export");
    let wrapper = emitted.plan_json.as_deref().map(|s| Wrapper::parse(s.as_bytes()).expect("Wrapper::parse"));
    (parsed, wrapper)
}

fn encode_word_calldata(selector: [u8; 4], words: &[u64]) -> Vec<u8> {
    let mut data = Vec::with_capacity(4 + 32 * words.len());
    data.extend_from_slice(&selector);
    for &w in words {
        data.extend_from_slice(&to_word(&BigUint::from(w)));
    }
    data
}

#[test]
fn rfc0022_distinguishing_cases_match_independent_spec() {
    let results =
        diff::run_distinguishing_cases(false, solc::Profile::Default, None, None).expect("distinguishing cases");
    assert_eq!(results.len(), 6);
    for r in &results {
        assert!(!r.ran_anvil, "case {} should not run Anvil in fast mode", r.name);
        assert!(r.vectors_checked > 0, "case {} checked zero vectors", r.name);
        assert!(r.disagreement.is_none(), "case {} disagreed: {:?}", r.name, r.disagreement);
    }

    let cases = distinguishing_cases();
    assert_eq!(cases.len(), 6);

    // Row 1: u16 `if x < 2 { x + 1 } else { x - 1 }` on 0 and 65535, plus exhaustive 0..=65535 agreement.
    let u16_t2 = &cases[0].program;
    assert_eq!(u16_t2.eval(&SpecInput::U16(0)), SpecOutcome::Return(vec!["1".to_owned()]));
    assert_eq!(u16_t2.eval(&SpecInput::U16(65_535)), SpecOutcome::Return(vec!["65534".to_owned()]));
    let (u16_t2_export, _) = parse_and_validate(u16_t2, "dc_u16_t2_exhaustive");
    let u16_t2_fn = &u16_t2_export.functions[0];
    for x in 0u16..=u16::MAX {
        let spec_out = u16_t2.eval(&SpecInput::U16(x));
        let interp_out = match interpret(u16_t2_fn, &[u128::from(x)]) {
            Some(v) => SpecOutcome::Return(vec![v.to_string()]),
            None => SpecOutcome::Revert,
        };
        assert_eq!(interp_out, spec_out, "u16 T=2 mismatch on input {x}");
        let expected_val = if x < 2 { x + 1 } else { x - 1 };
        assert_eq!(spec_out, SpecOutcome::Return(vec![expected_val.to_string()]), "u16 T=2 spec on {x}");
    }

    // Row 2: u16 `T = 1` vs `T = 2` on input 1 -> 0 vs 2.
    let u16_t1 = &cases[1].program;
    let u16_t2_eq = &cases[2].program;
    assert_eq!(u16_t1.eval(&SpecInput::U16(1)), SpecOutcome::Return(vec!["0".to_owned()]));
    assert_eq!(u16_t2_eq.eval(&SpecInput::U16(1)), SpecOutcome::Return(vec!["2".to_owned()]));
    let (t1_exp, _) = parse_and_validate(u16_t1, "dc_u16_t1");
    let (t2_exp, _) = parse_and_validate(u16_t2_eq, "dc_u16_t2_eq");
    assert_eq!(interpret(&t1_exp.functions[0], &[1]), Some(0));
    assert_eq!(interpret(&t2_exp.functions[0], &[1]), Some(2));

    // Row 3: u8 `x + 2` on 253 -> 255 and 254 -> Revert, plus `mir::analysis::domain` admits 0..=253 ONLY.
    let u8_add2 = &cases[3].program;
    assert_eq!(u8_add2.eval(&SpecInput::U8(253)), SpecOutcome::Return(vec!["255".to_owned()]));
    assert_eq!(u8_add2.eval(&SpecInput::U8(254)), SpecOutcome::Revert);
    let (u8_exp, _) = parse_and_validate(u8_add2, "dc_u8_add2");
    let u8_fn = &u8_exp.functions[0];
    let dom = domain(u8_fn).expect("u8 x + 2 domain");
    assert_eq!(dom, Domain { max_input: 253, offset: 2 });
    for x in 0u8..=u8::MAX {
        let in_domain = u128::from(x) <= dom.max_input;
        let spec_out = u8_add2.eval(&SpecInput::U8(x));
        let interp_out = interpret(u8_fn, &[u128::from(x)]);
        if in_domain {
            assert_eq!(spec_out, SpecOutcome::Return(vec![(u16::from(x) + 2).to_string()]), "u8 spec on {x}");
            assert_eq!(interp_out, Some(u128::from(x) + 2), "u8 interp on {x}");
        } else {
            assert!(x >= 254, "out-of-domain input must be >= 254, got {x}");
            assert_eq!(spec_out, SpecOutcome::Revert, "u8 spec should revert on {x}");
            assert_eq!(interp_out, None, "u8 interp should fail on {x}");
        }
    }

    // Row 4: word selecting `mul` vs `div` with zero divisor — inline AND acyclic-helper versions.
    let word_inline = &cases[4].program;
    let word_helper = &cases[5].program;
    assert_ne!(
        word_inline.canonical_fingerprint(),
        word_helper.canonical_fingerprint(),
        "inline and helper versions must be structurally distinct"
    );
    let (inline_exp, _) = parse_and_validate(word_inline, "dc_word_inline");
    let (helper_exp, _) = parse_and_validate(word_helper, "dc_word_helper");
    let inline_entry = inline_exp.function("mul_or_div").expect("inline entry");
    let helper_entry = helper_exp.function("mul_or_div").expect("helper entry");

    let word_checks: [([u64; 4], SpecOutcome); 5] = [
        ([0, 7, 3, 0], SpecOutcome::Return(vec!["21".to_owned()])),
        ([1, 7, 3, 0], SpecOutcome::Revert),
        ([1, 7, 3, 2], SpecOutcome::Return(vec!["3".to_owned()])),
        ([0, 0, 99, 0], SpecOutcome::Return(vec!["0".to_owned()])),
        ([1, 7, 0, 0], SpecOutcome::Revert),
    ];
    for (args, expected) in word_checks {
        let input = SpecInput::Word(args.iter().map(u64::to_string).collect());
        let inline_spec = word_inline.eval(&input);
        let helper_spec = word_helper.eval(&input);
        assert_eq!(inline_spec, expected, "inline spec on {args:?}");
        assert_eq!(helper_spec, expected, "helper spec on {args:?}");
        assert_eq!(inline_spec, helper_spec, "inline vs helper spec on {args:?}");

        let limb_args: Vec<u128> = args.iter().map(|&v| u128::from(v)).collect();
        let inline_interp = interpret_all(inline_entry, &inline_exp.functions, &limb_args);
        let helper_interp = interpret_all(helper_entry, &helper_exp.functions, &limb_args);
        assert_eq!(inline_interp, helper_interp, "inline vs helper interp on {args:?}");
        match &expected {
            SpecOutcome::Return(words) => {
                let want: u128 = words[0].parse().expect("u128 word");
                assert_eq!(inline_interp, Some(vec![want, 0]), "interp value on {args:?}");
            }
            SpecOutcome::Revert => assert_eq!(inline_interp, None, "interp revert on {args:?}"),
        }
    }
}

#[test]
fn renaming_a_program_counts_as_duplicate() {
    let mut rng = Rng::new(20261221);
    let mut programs: Vec<SpecProgram> = distinguishing_cases().into_iter().map(|c| c.program).collect();
    for idx in 0..24 {
        programs.push(generate_program(&mut rng, idx));
    }

    let mut seen_u8 = false;
    let mut seen_u16 = false;
    let mut seen_word = false;
    let mut seen_fps = HashSet::new();

    for prog in &programs {
        match prog {
            SpecProgram::U8(_) => seen_u8 = true,
            SpecProgram::U16(_) => seen_u16 = true,
            SpecProgram::Word(_) => seen_word = true,
        }
        let orig_fp = prog.canonical_fingerprint();
        let renamed_a = rename_program(prog, "renamed_a");
        let renamed_b = rename_program(prog, "alt_name_2");
        assert_ne!(prog.endpoint_name(), renamed_a.endpoint_name(), "endpoint name must change");
        assert_eq!(orig_fp, renamed_a.canonical_fingerprint(), "renaming changed fingerprint for {prog:?}");
        assert_eq!(orig_fp, renamed_b.canonical_fingerprint(), "renaming changed fingerprint for {prog:?}");

        let _ = seen_fps.insert(orig_fp);
        let before = seen_fps.len();
        assert!(!seen_fps.insert(renamed_a.canonical_fingerprint()), "renamed_a must count as duplicate");
        assert!(!seen_fps.insert(renamed_b.canonical_fingerprint()), "renamed_b must count as duplicate");
        assert_eq!(seen_fps.len(), before, "renamed programs must not inflate distinct count");
    }

    assert!(seen_u8 && seen_u16 && seen_word, "must cover U8, U16, and Word families");
}

#[test]
fn deterministic_fast_campaign_covers_supported_language() {
    let cfg = CampaignConfig {
        seed: 20261221,
        count: 300,
        input_mode: InputMode::Fast,
        run_anvil: false,
        anvil_limit: 0,
        run_rattle: false,
        rattle_limit: 0,
        fault: Fault::None,
        out_dir: None,
        ..CampaignConfig::default()
    };
    let report = diff::run_campaign(&cfg).expect("fast campaign");

    assert_eq!(report.disagreements_found, 0, "unexpected disagreements: {:?}", report.reproducers);
    assert!(report.distinct_valid >= 250, "distinct_valid too low: {}", report.distinct_valid);
    assert_eq!(report.rejected_by_validator, 0, "validator rejected generated programs");
    assert_eq!(report.refactor_pair_disagreements, 0, "refactor pair disagreed");
    assert!(report.refactor_pairs_checked > 0, "expected refactor pairs to be checked");

    assert_eq!(report.layers.reached_spec, report.distinct_valid);
    assert_eq!(report.layers.reached_validator, report.distinct_valid);
    assert_eq!(report.layers.reached_interp, report.distinct_valid);
    assert_eq!(report.layers.reached_yul, report.distinct_valid);
    assert!(report.layers.reached_analysis > 0);
    assert_eq!(report.layers.reached_anvil, 0);

    for width in ["u8", "u16", "word"] {
        assert!(
            report.features.by_width.get(width).copied().unwrap_or(0) > 0,
            "missing coverage for width `{width}`: {:?}",
            report.features.by_width
        );
    }
    for op in ["add", "sub", "mul", "div", "rem", "lt", "le", "gt", "ge", "eq", "ne", "bit-and", "bit-or", "bit-xor"] {
        assert!(
            report.features.by_op.get(op).copied().unwrap_or(0) > 0,
            "missing coverage for op `{op}`: {:?}",
            report.features.by_op
        );
    }

    assert!(report.features.branches > 0, "missing single branches");
    assert!(report.features.seq_branches > 0, "missing sequential branches");
    assert!(report.features.nested_branches > 0, "missing nested branches (depth >= 2)");
    assert!(report.features.tuples > 0, "missing tuples");
    assert!(report.features.helper_calls > 0, "missing acyclic helper calls");
    assert!(report.features.helper_in_arm > 0, "missing helper-in-arm calls");
    assert!(report.features.multi_output > 0, "missing multi-output endpoints");
    assert!(report.features.reordered_output > 0, "missing reordered ABI outputs");
    assert!(!report.untested_combinations.is_empty(), "must report untested combinations honestly");

    // Re-running with the same seed must produce identical counts despite parallel batching.
    let repeat = diff::run_campaign(&cfg).expect("repeat fast campaign");
    assert_eq!(repeat.attempted, report.attempted);
    assert_eq!(repeat.distinct_valid, report.distinct_valid);
    assert_eq!(repeat.duplicates, report.duplicates);
    assert_eq!(repeat.total_inputs_checked, report.total_inputs_checked);
    assert_eq!(repeat.layers, report.layers);
    assert_eq!(repeat.features, report.features);
}

#[test]
fn controlled_faults_are_detected_shrunk_and_replayed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let results = diff::run_fault_self_check(false, solc::Profile::Default, None, None, Some(dir.path()))
        .expect("fault self check");
    assert_eq!(results.len(), 2);

    let expected = [
        (Fault::WrongResult, DisagreementKind::WrongResult),
        (Fault::WrongAdmission, DisagreementKind::WrongAdmission),
    ];
    for (res, (want_fault, want_kind)) in results.iter().zip(expected) {
        assert_eq!(res.fault, want_fault);
        assert_eq!(res.kind, want_kind);
        assert_eq!(res.layer, Layer::Interpreter);
        assert!(
            res.reduced_size < res.original_size,
            "expected {} to shrink strictly: {} -> {}",
            res.fault,
            res.original_size,
            res.reduced_size
        );
        assert!(res.replay.reproduced, "replay did not reproduce {}: {}", res.fault, res.replay.detail);

        let path = res.repro_path.as_ref().expect("saved reproducer path");
        assert!(path.is_file(), "reproducer file missing at {}", path.display());

        // Reload from `barchan.repro/1` JSON and replay via library API.
        let reloaded = Reproducer::read_file(path).expect("reload reproducer");
        assert_eq!(reloaded.schema, REPRO_SCHEMA);
        assert_eq!(reloaded.fault, want_fault);
        assert_eq!(reloaded.failing_layer, Layer::Interpreter);
        assert_eq!(reloaded.disagreement_kind, want_kind);
        let lib_replay = replay(&reloaded, None, None).expect("library replay");
        assert!(lib_replay.reproduced, "library replay failed: {}", lib_replay.detail);
        assert_eq!(lib_replay.layer, Layer::Interpreter);
        assert_eq!(lib_replay.disagreement.as_ref().map(|d| d.kind), Some(want_kind));

        // Replay via CLI binary with `--expect-disagreement`.
        let ok_out = Command::new(env!("CARGO_BIN_EXE_barchan"))
            .arg("replay")
            .arg(path)
            .arg("--expect-disagreement")
            .output()
            .expect("spawn barchan replay");
        assert!(
            ok_out.status.success(),
            "CLI replay --expect-disagreement failed for {}:\nstdout: {}\nstderr: {}",
            res.fault,
            String::from_utf8_lossy(&ok_out.stdout),
            String::from_utf8_lossy(&ok_out.stderr)
        );

        // Without `--expect-disagreement`, reproducing a disagreement must exit non-zero.
        let fail_out = Command::new(env!("CARGO_BIN_EXE_barchan"))
            .arg("replay")
            .arg(path)
            .output()
            .expect("spawn barchan replay without flag");
        assert!(!fail_out.status.success(), "CLI replay without --expect-disagreement must fail on active bug");
    }
}

#[test]
fn repro_schema_round_trips_and_rejects_tampered_mir() {
    let cases = distinguishing_cases();
    let u8_case = &cases[3]; // u8 x + 2
    let inputs: Vec<SpecInput> = u8_case.vectors.iter().map(|(i, _)| i.clone()).collect();
    let exec =
        check_program(&u8_case.program, "repro_roundtrip", &inputs, Fault::WrongResult, None).expect("check_program");
    let disagreement = exec.disagreement.expect("expected WrongResult disagreement");
    let repro = Reproducer::from_disagreement(
        20261221,
        3,
        "repro_roundtrip",
        solc::Profile::Default,
        Fault::WrongResult,
        u8_case.program.clone(),
        &disagreement,
        None,
    )
    .expect("from_disagreement");

    assert_eq!(repro.schema, REPRO_SCHEMA);

    // Round-trip via JSON Value, serde string, and file on disk.
    let via_value = Reproducer::from_json(&repro.to_json()).expect("from_json");
    assert_eq!(repro, via_value);

    let json_text = serde_json::to_string_pretty(&repro).expect("serialize");
    let via_serde: Reproducer = serde_json::from_str(&json_text).expect("deserialize");
    assert_eq!(repro, via_serde);

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("repro.json");
    repro.write_file(&file).expect("write_file");
    let via_file = Reproducer::read_file(&file).expect("read_file");
    assert_eq!(repro, via_file);

    // Valid bundle replays cleanly.
    let ok = replay(&via_file, None, None).expect("valid replay");
    assert!(ok.reproduced);

    // Editing `mir_text` out of sync with `spec` (while remaining valid MIR) must be rejected.
    let mut tampered = via_file;
    assert!(tampered.mir_text.contains("const u8 2"), "expected `const u8 2` in MIR:\n{}", tampered.mir_text);
    tampered.mir_text = tampered.mir_text.replacen("const u8 2", "const u8 3", 1);
    let err = replay(&tampered, None, None).expect_err("tampered mir_text must be rejected");
    assert!(err.to_string().contains("does not match emit_mir"), "unexpected error: {err:#}");

    // Unsupported schema tag must be rejected on parse.
    let mut bad_schema = repro.to_json();
    bad_schema["schema"] = serde_json::Value::String("barchan.repro/999".to_owned());
    let schema_err = Reproducer::from_json(&bad_schema).expect_err("bad schema must be rejected");
    assert!(schema_err.to_string().contains("unsupported reproducer schema"), "unexpected error: {schema_err:#}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn rfc0022_distinguishing_cases_run_on_anvil() {
    let (solc, anvil) = common::tools();
    for profile in solc::Profile::ALL {
        distinguishing_cases_on_anvil(profile, &solc, &anvil);
    }
}

fn distinguishing_cases_on_anvil(profile: solc::Profile, solc: &Path, anvil: &Path) {
    let results =
        diff::run_distinguishing_cases(true, profile, Some(solc), Some(anvil)).expect("anvil distinguishing cases");
    assert_eq!(results.len(), 6);
    for r in &results {
        assert!(r.ran_anvil, "case {} did not reach Anvil", r.name);
        assert!(r.vectors_checked > 0, "case {} checked zero vectors", r.name);
        assert!(r.disagreement.is_none(), "case {} disagreed on Anvil: {:?}", r.name, r.disagreement);
    }

    // Explicitly verify exact ABI output words, exact empty `0x` revert data, and inline-vs-helper
    // bytecode equivalence on a live local Anvil node.
    let cases = distinguishing_cases();
    let node = Node::start_without_tracing(anvil).expect("start anvil");

    let deploy = |prog: &SpecProgram, name: &str| {
        let (exp, wrapper) = parse_and_validate(prog, name);
        let (abi, yul) = codegen::contract(&exp, wrapper.as_ref(), profile).expect("codegen::contract");
        let obj = object_name(&exp.crate_name);
        let compiled = solc::compile(solc, &format!("{name}.yul"), &obj, &yul, profile).expect("solc::compile");
        let (addr, installed) = node.deploy(&compiled.creation).expect("deploy");
        assert_eq!(installed, compiled.runtime, "deployed runtime mismatch for {name}");
        (addr, abi.functions[0].selector())
    };

    // Row 3 on Anvil: u8 `x + 2` returns 255 on 253 and reverts with exact empty `0x` on 254.
    let (u8_addr, u8_sel) = deploy(&cases[3].program, "dc_anvil_u8");
    let call_253 = encode_word_calldata(u8_sel, &[253]);
    let call_254 = encode_word_calldata(u8_sel, &[254]);
    let u8_outcomes = node.call_batch(&u8_addr, &[(&call_253, 0), (&call_254, 0)]).expect("call u8");
    assert_eq!(u8_outcomes[0], Outcome::Returned(to_word(&BigUint::from(255u64)).to_vec()));
    assert_eq!(u8_outcomes[1], Outcome::Reverted(vec![]));

    // Row 4 on Anvil: inline and acyclic-helper word contracts return identical ABI words & empty reverts.
    let (inline_addr, inline_sel) = deploy(&cases[4].program, "dc_anvil_word_inline");
    let (helper_addr, helper_sel) = deploy(&cases[5].program, "dc_anvil_word_helper");
    assert_eq!(inline_sel, helper_sel, "inline and helper contracts share the same ABI signature");

    let expected_calls: [([u64; 4], Outcome); 3] = [
        ([0, 7, 3, 0], Outcome::Returned(to_word(&BigUint::from(21u64)).to_vec())),
        ([1, 7, 3, 0], Outcome::Reverted(vec![])),
        ([1, 7, 3, 2], Outcome::Returned(to_word(&BigUint::from(3u64)).to_vec())),
    ];
    let calldatas: Vec<Vec<u8>> =
        expected_calls.iter().map(|(args, _)| encode_word_calldata(inline_sel, args)).collect();
    let batch: Vec<(&[u8], u64)> = calldatas.iter().map(|d| (d.as_slice(), 0)).collect();
    let inline_out = node.call_batch(&inline_addr, &batch).expect("call inline");
    let helper_out = node.call_batch(&helper_addr, &batch).expect("call helper");
    for ((args, want), (got_in, got_hl)) in expected_calls.into_iter().zip(inline_out.into_iter().zip(helper_out)) {
        assert_eq!(got_in, want, "inline Anvil outcome on {args:?}");
        assert_eq!(got_hl, want, "helper Anvil outcome on {args:?}");
        assert_eq!(got_in, got_hl, "inline vs helper Anvil outcome on {args:?}");
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn controlled_anvil_faults_are_detected_shrunk_and_replayed() {
    let (solc, anvil) = common::tools();
    for profile in solc::Profile::ALL {
        faults_are_detected_on_anvil(profile, &solc, &anvil);
    }
}

fn faults_are_detected_on_anvil(profile: solc::Profile, solc: &Path, anvil: &Path) {
    let dir = tempfile::tempdir().expect("tempdir");
    let results = diff::run_fault_self_check(true, profile, Some(solc), Some(anvil), Some(dir.path()))
        .expect("anvil fault self check");
    assert_eq!(results.len(), 2);

    let expected = [
        (Fault::WrongResult, DisagreementKind::WrongResult),
        (Fault::WrongAdmission, DisagreementKind::WrongAdmission),
    ];
    for (res, (want_fault, want_kind)) in results.iter().zip(expected) {
        assert_eq!(res.fault, want_fault);
        assert_eq!(res.kind, want_kind);
        assert_eq!(res.layer, Layer::Anvil, "expected Anvil layer for {}", res.fault);
        assert!(
            res.reduced_size < res.original_size,
            "expected {} to shrink strictly on Anvil: {} -> {}",
            res.fault,
            res.original_size,
            res.reduced_size
        );
        assert!(res.replay.reproduced, "Anvil replay failed for {}: {}", res.fault, res.replay.detail);
        assert_eq!(res.replay.layer, Layer::Anvil);

        let path = res.repro_path.as_ref().expect("saved Anvil reproducer path");
        let reloaded = Reproducer::read_file(path).expect("reload Anvil reproducer");
        assert_eq!(reloaded.schema, REPRO_SCHEMA);
        assert_eq!(reloaded.profile, profile);
        assert_eq!(reloaded.failing_layer, Layer::Anvil);
        assert_eq!(reloaded.disagreement_kind, want_kind);

        let cli = Command::new(env!("CARGO_BIN_EXE_barchan"))
            .arg("replay")
            .arg(path)
            .arg("--expect-disagreement")
            .arg("--solc")
            .arg(solc)
            .arg("--anvil")
            .arg(anvil)
            .output()
            .expect("spawn barchan replay on Anvil");
        assert!(
            cli.status.success(),
            "CLI Anvil replay failed for {}:\nstdout: {}\nstderr: {}",
            res.fault,
            String::from_utf8_lossy(&cli.stdout),
            String::from_utf8_lossy(&cli.stderr)
        );
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn seeded_anvil_campaign_matches_independent_spec() {
    let (solc, anvil) = common::tools();
    for profile in solc::Profile::ALL {
        seeded_campaign(profile, &solc, &anvil);
    }
}

fn seeded_campaign(profile: solc::Profile, solc: &Path, anvil: &Path) {
    let cfg = CampaignConfig {
        seed: 20261221,
        count: 60,
        input_mode: InputMode::AnvilCampaign,
        run_anvil: true,
        anvil_limit: 60,
        run_rattle: false,
        rattle_limit: 0,
        fault: Fault::None,
        out_dir: None,
        solc: Some(solc.to_owned()),
        profile,
        anvil: Some(anvil.to_owned()),
        ..CampaignConfig::default()
    };
    let report = diff::run_campaign(&cfg).expect("seeded Anvil campaign");
    assert_eq!(report.disagreements_found, 0, "unexpected Anvil disagreements: {:?}", report.reproducers);
    assert_eq!(report.refactor_pair_disagreements, 0, "unexpected refactor pair disagreements");
    assert_eq!(report.rejected_by_validator, 0, "validator rejected generated programs");
    assert!(
        report.layers.reached_anvil >= 50,
        "expected >= 50 programs to reach Anvil, got {}",
        report.layers.reached_anvil
    );
}

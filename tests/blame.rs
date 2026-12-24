//! RFC 0031: a failed proof points at the author's clause and expression.
//!
//! The recorded cases are real Rattle output (`tests/fixtures/diagnostics`). The expected places and values are read
//! off each source by hand.

use std::fs;
use std::path::{Path, PathBuf};

use barchan::blame::explain;
use barchan::diagnostics::{Category, Diagnostic, Stage, format_human_error, parse_bazel_rattle_failure};

fn fixture(case: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/diagnostics").join(case)
}

/// The project name in the recorded output, which stages the crate as `gen/project/<name>`.
fn staged_prefix(output: &str) -> String {
    let (_, rest) = output.split_once("//gen/project/").expect("a staged target");
    format!("gen/project/{}/", rest.split([':', '/']).next().unwrap())
}

fn explained(case: &str, sources: &Path) -> (Diagnostic, Diagnostic) {
    let output = fs::read_to_string(fixture(case).join("output.txt")).unwrap();
    // The guard crate's output names the author's crate nowhere else than in the guard's own name.
    let (stage, prefix) = match case {
        "guard" => (Stage::GuardProof, "gen/project/guard/".to_owned()),
        "guard_both" => (Stage::GuardProof, "gen/project/both/".to_owned()),
        _ => (Stage::SourceProof, staged_prefix(&output)),
    };
    let plain = parse_bazel_rattle_failure(&output, stage, "//gen/project/case:evm", Some(&prefix));
    (plain.clone(), explain(plain, &output, Some(&prefix), sources, ""))
}

struct Case {
    name: &'static str,
    message: &'static str,
    at: &'static str,
    /// The start of each related line, in order.
    see: &'static [&'static str],
}

const CASES: &[Case] = &[
    Case {
        name: "step",
        message: "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1",
        at: "src/lib.rt:6:5",
        see: &["src/lib.rt:8:5: `increment` returns `x + 2` here"],
    },
    Case {
        name: "step_overflow",
        message: "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1 (and 1 more goal fails)",
        at: "src/lib.rt:6:5",
        see: &[
            "src/lib.rt:8:5: `increment` returns `x + 2` here",
            "src/lib.rt:8:5: `x + 2` in `increment` overflows at x = 254, which its `requires` admits",
        ],
    },
    Case {
        name: "clauses",
        message: "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1 (and 1 more goal fails)",
        at: "src/lib.rt:7:5",
        see: &[
            "src/lib.rt:10:5: `increment` returns `x + 2` here",
            "src/lib.rt:8:5: `increment` returns `x + 2`, but its `ensures` promises `result < 100`: at x = 98 it returns 100",
        ],
    },
    Case {
        name: "branch",
        message: "`increment` returns `y + 1`, but its `ensures` promises `10 ≤ x → result ≡ x * 2`: at x = 10 it returns 21, not 20",
        at: "src/lib.rt:7:5",
        see: &["src/lib.rt:13:9: `increment` returns `y + 1` here"],
    },
    Case {
        name: "early_return",
        message: "`increment` returns 9 at x = 7, but its `ensures` promises 8: `result ≡ x + 1` (and 1 more goal fails)",
        at: "src/lib.rt:6:5",
        see: &[
            "src/lib.rt:9:24: `increment` returns `9` here",
            "src/lib.rt:7:5: `increment` returns 9 at x = 7, but its `ensures` promises 8: `result ≡ x + 1`",
        ],
    },
    Case {
        name: "named_clause",
        message: "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1 (and 1 more goal fails)",
        at: "src/lib.rt:6:5",
        see: &[
            "src/lib.rt:11:5: `increment` returns `x + 2` here",
            "src/lib.rt:18:5: `second` returns `r`, but its `ensures` promises `result ≡ x + 3`: at x = 0 it returns 4, not 3",
        ],
    },
    Case {
        name: "long_clause",
        message: "`increment` returns `first_operand * second_operand`, but its `ensures` promises `result ≡ first_operand * second_operand + first_operand * second_oper...`: at first_operand = 0, second_operand = 0 it returns 0, not 12345678 (and 1 more goal fails)",
        at: "src/lib.rt:6:5",
        see: &[
            "src/lib.rt:11:5: `increment` returns `first_operand * second_operand` here",
            "src/lib.rt:11:5: Rattle cannot prove that `first_operand * second_operand` in `increment` does not overflow",
        ],
    },
    // The caller's promise is unproved only because the helper's is wrong, so the helper comes first.
    Case {
        name: "modules",
        message: "`bump` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1 (and 1 more goal fails)",
        at: "src/math.rt:6:5",
        see: &[
            "src/math.rt:8:5: `bump` returns `x + 2` here",
            "src/lib.rt:8:5: Rattle cannot prove that `increment`, which returns `bump(x)`, keeps its `ensures` promise `result ≡ x + 2`",
        ],
    },
    Case {
        name: "call",
        message: "`scale` calls `half(x)`, but `half` requires `x < 1000`: at x = 1000, y = 0 the call is `half(x = 1000)` (and 2 more goals fail)",
        at: "src/lib.rt:17:6",
        see: &[
            "src/lib.rt:5:5: `half` requires `x < 1000` here",
            "src/lib.rt:15:5: Rattle cannot prove that `scale`, which returns `(half(x), y - 1)`, keeps its `ensures` promise `result.1 ≡ y + 1`",
            "src/lib.rt:17:15: Rattle cannot prove that `y - 1` in `scale` does not go below zero",
        ],
    },
    Case {
        name: "overflow",
        message: "`y + 1` in `increment` overflows at x = 254, which its `requires` admits",
        at: "src/lib.rt:8:20",
        see: &["src/lib.rt:5:5: `increment` admits every input with `x < 255`"],
    },
    Case {
        name: "guard",
        message: "the EVM code admits x = 253, which `requires { x < 253 }` of `increment` excludes",
        at: "src/lib.rt:5:5",
        see: &[],
    },
    // `x = 65468` is the first input that only the second clause excludes.
    Case {
        name: "guard_both",
        message: "the EVM code admits x = 65468, which `requires { x < 65468 }` of `increment` excludes",
        at: "src/lib.rt:6:5",
        see: &[],
    },
    // The subtraction in `swapped` and the call in the `match` of `hidden` keep Rattle's words.
    Case {
        name: "names",
        message: "`crossed` calls `mn(y, x)`, but `mn` requires `x < 100`: at x = 0, y = 100 the call is `mn(x = 100, y = 0)` (and 2 more goals fail)",
        at: "src/lib.rt:16:5",
        see: &["src/lib.rt:5:5: `mn` requires `x < 100` here"],
    },
    // In the rest, some value that Rattle's solver found is not one that the code gets to.
    Case {
        name: "late_revert",
        message: "`x / y` in `quota` divides by zero at x = 0, y = 0, which its `requires` admits (and 1 more goal fails)",
        at: "src/lib.rt:8:13",
        see: &[
            "src/lib.rt:5:5: `quota` admits every input with `x < 200`",
            "src/lib.rt:6:5: Rattle cannot prove that `quota`, which returns `q + 7`, keeps its `ensures` promise `result < 7`",
        ],
    },
    Case {
        name: "arm_revert",
        message: "`x - y` in `gap` goes below zero at x = 0, y = 1, and `gap` has no `requires` (and 2 more goals fail)",
        at: "src/lib.rt:7:16",
        see: &[
            "src/lib.rt:7:31: `x + 1` in `gap` overflows at x = 65535, y = 0, and `gap` has no `requires`",
            "src/lib.rt:5:5: Rattle cannot prove that `gap` keeps its `ensures` promise `result ≡ x + 1`",
        ],
    },
    Case {
        name: "later_operation",
        message: "`x / y` in `less` divides by zero at x = 0, y = 0, and `less` has no `requires` (and 1 more goal fails)",
        at: "src/lib.rt:6:13",
        see: &["src/lib.rt:7:5: Rattle cannot prove that `q - 1` in `less` does not go below zero"],
    },
    Case {
        name: "later_call",
        message: "`x / y` in `gate` divides by zero at x = 0, y = 0, and `gate` has no `requires` (and 1 more goal fails)",
        at: "src/lib.rt:13:13",
        see: &[
            "src/lib.rt:14:5: Rattle cannot prove that the call `pos(q)` in `gate` meets `0 < n`, which `pos` requires",
        ],
    },
    Case {
        name: "reassigned",
        message: "Rattle cannot prove that `pick` keeps its `ensures` promise `result ≡ 1`",
        at: "src/lib.rt:5:5",
        see: &["src/lib.rt:8:17: `pick` returns `1` here", "src/lib.rt:8:28: `pick` returns `2` here"],
    },
    Case {
        name: "shadowed",
        message: "`choose` returns 2 at x = 0, y = 100, but its `ensures` promises 1: `result ≡ 1`",
        at: "src/lib.rt:6:5",
        see: &["src/lib.rt:10:32: `choose` returns `2` here"],
    },
    Case {
        name: "unread_requires",
        message: "Rattle cannot prove that `bump`, which returns `x + 250`, keeps its `ensures` promise `result ≡ x + 1` (and 1 more goal fails)",
        at: "src/lib.rt:6:5",
        see: &[
            "src/lib.rt:8:5: `bump` returns `x + 250` here",
            "src/lib.rt:8:5: Rattle cannot prove that `x + 250` in `bump` does not overflow",
        ],
    },
];

#[test]
fn recorded_failures_point_at_the_clause_and_the_code() {
    for case in CASES {
        let (plain, diag) = explained(case.name, &fixture(case.name));
        assert_eq!(diag.message, case.message, "{}", case.name);
        assert_eq!(diag.location.as_ref().unwrap().to_string(), case.at, "{}", case.name);
        let see: Vec<String> = diag.related.iter().map(|r| format!("{}: {}", r.location, r.message)).collect();
        assert_eq!(see, case.see, "{}", case.name);

        // The classification and Rattle's own words stay.
        assert_eq!((diag.category, diag.stage), (plain.category, plain.stage));
        assert_eq!((&diag.cause, &diag.obligation), (&plain.cause, &plain.obligation));
        let raw = |d: &Diagnostic| d.details.as_ref().unwrap()["raw_excerpt"].clone();
        assert_eq!(raw(&diag), raw(&plain));
        assert!(raw(&diag).as_str().unwrap().contains("has goals that its tactic doesn't prove"), "{}", case.name);
    }
}

#[test]
fn operations_that_span_lines_are_found_at_their_first_line() {
    let (_, diag) = explained("multiline", &fixture("multiline"));
    assert_eq!(diag.location.unwrap().to_string(), "src/lib.rt:10:13");
    assert_eq!(
        diag.message,
        "`a / z` in `increment` divides by zero at x = 0, y = 0, z = 0, which its `requires` admits (and 4 more goals fail)"
    );
    let at: Vec<String> = diag.related.iter().map(|r| r.location.to_string()).collect();
    // The requires, the promise, the product, the inner sum and the outer sum. Rattle's inputs for the sums have
    // z = 0, where the division reverts first, so neither is stated as a fact.
    assert_eq!(at, ["src/lib.rt:5:5", "src/lib.rt:6:5", "src/lib.rt:8:13", "src/lib.rt:12:11", "src/lib.rt:11:5"]);
    for sum in &diag.related[3..] {
        assert!(sum.message.starts_with("Rattle cannot prove that"), "{}", sum.message);
    }
}

#[test]
fn json_and_human_reports_carry_the_related_place_and_the_next_step() {
    let (_, diag) = explained("step", &fixture("step"));
    let json = diag.json();
    assert_eq!(json["location"], serde_json::json!({ "file": "src/lib.rt", "line": 6, "column": 5 }));
    assert_eq!(json["related"][0]["location"], serde_json::json!({ "file": "src/lib.rt", "line": 8, "column": 5 }));
    assert_eq!(json["details"]["obligations"][0]["location"], json["location"]);
    assert_eq!(json["details"]["obligations"][0]["counterexample"], "at `known.args.x` = `0`");
    assert_eq!(json["details"]["obligations"][0]["counterexample_confirmed"], true);
    // The division reverts first at the values that Rattle gives for the promise.
    let (_, late) = explained("late_revert", &fixture("late_revert"));
    let obligations = &late.json()["details"]["obligations"];
    let confirmed = [0, 1].map(|i| obligations[i]["counterexample_confirmed"].as_bool().unwrap());
    assert_eq!((confirmed, obligations[1]["counterexample"].is_string()), ([true, false], true), "{obligations:#}");
    let human = format_human_error(&diag, None);
    assert!(human.contains("\n  at: src/lib.rt:6:5\n  see: src/lib.rt:8:5: "), "{human}");
    assert!(
        human.contains("next: Make `x + 2` (src/lib.rt:8:5) and `result ≡ x + 1` (src/lib.rt:6:5) agree."),
        "{human}"
    );
    assert!(human.contains("`ORACLE`"), "{human}");
}

#[test]
fn quoted_code_leaves_out_its_comments() {
    let original = fs::read_to_string(fixture("step").join("src/lib.rt")).unwrap();
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("src/lib.rt"), original.replacen("x + 2", "x /* one /* too */ many */ + 2", 1)).unwrap();
    let (_, diag) = explained("step", dir.path());
    assert!(diag.message.starts_with("`increment` returns `x + 2`, but"), "{}", diag.message);
}

/// Each edit makes the source disagree with the recorded goal, or leaves two answers.
#[test]
fn a_goal_without_one_answer_keeps_rattles_report() {
    let (plain, diag) = explained("repeated_call", &fixture("repeated_call"));
    assert_eq!(diag, plain);

    let edits: [(&str, &str, &str); 5] = [
        ("another clause text", "result ≡ x + 1", "result ≡ x + 9"),
        ("a clause that gained a name", "ensures {", "ensures step {"),
        ("no function on the reported line", "#[total]\n", "#[total]\n\n"),
        ("a body on another line", "    x + 2\n", "\n    x + 2\n"),
        ("a body that does not parse", "    x + 2\n", "    x + \n"),
    ];
    let original = fs::read_to_string(fixture("step").join("src/lib.rt")).unwrap();
    for (what, from, to) in edits {
        let edited = original.replacen(from, to, 1);
        assert_ne!(edited, original, "{what}");
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("src")).unwrap();
        fs::write(dir.path().join("src/lib.rt"), edited).unwrap();
        let (plain, diag) = explained("step", dir.path());
        assert_eq!(diag, plain, "{what}");
        assert_eq!(diag.location.unwrap().line, Some(4), "{what}");
    }

    let empty = tempfile::tempdir().unwrap();
    let (plain, diag) = explained("step", empty.path());
    assert_eq!(diag, plain, "no sources");
}

#[test]
fn a_name_out_of_scope_is_a_source_error() {
    let (plain, diag) = explained("scope", &fixture("scope"));
    assert_eq!(diag, plain);
    assert_eq!(diag.category, Category::SyntaxError);
    assert_eq!(diag.location.unwrap().to_string(), "src/lib.rt:6:30");
}

/// One goal for each of many functions, which took minutes when each lookup read the file again.
#[test]
fn many_goals_are_explained_in_a_moment() {
    let count = 1500;
    let (mut text, mut output) = (String::new(), String::from("ERROR: //gen/project/p:p failed: rattle failed\n"));
    for i in 0..count {
        text.push_str(&format!("pub fn f{i}(x: u8) -> u8\n    ensures {{ result ≡ x }}\n{{\n    x + 1\n}}\n"));
        output.push_str(&format!(
            "error: `f{i}` has goals that its tactic doesn't prove\n --> gen/project/p/src/lib.rt:{}:1\n    \
             goal returns, line {} : ⟦result ≡ x⟧ where x = args.x, result = args.x + 1\n      -- at `known.args.x` = `0`\n",
            5 * i + 1,
            5 * i + 4
        ));
    }
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("src/lib.rt"), text).unwrap();
    let prefix = Some("gen/project/p/");
    let plain = parse_bazel_rattle_failure(&output, Stage::SourceProof, "//gen/project/p:evm", prefix);
    let started = std::time::Instant::now();
    let diag = explain(plain, &output, prefix, dir.path(), "");
    assert_eq!(diag.related.len(), count);
    assert!(diag.related[count - 1].message.starts_with("`f1499` returns `x + 1`"), "{:?}", diag.related[count - 1]);
    assert!(started.elapsed().as_secs() < 10, "{:?}", started.elapsed());
}

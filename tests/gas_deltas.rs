//! RFC 0032: `scripts/gas-deltas.py` on two small reports of `barchan benchmark`.

use std::process::{Command, Output};

use serde_json::{Value, json};

mod common;
use common::repo;

/// A report with a deployment and calls, as (id, Barchan gas). Solidity takes 100 for each.
fn report(rows: &[(&str, u64)]) -> Value {
    let row = |(id, gas): &(&str, u64)| {
        json!({
            "id": id, "label": id, "scope": "subject", "deployment": "deploy", "workload": { "script": [id] },
            "verdict": if *gas <= 100 { "met" } else { "missed" },
            "gas": { "barchan": gas, "solidity": 100 }, "refund": { "barchan": 5, "solidity": 5 },
            "by_work": { "barchan": { "storage": gas + 5 }, "solidity": { "storage": 105 } },
        })
    };
    json!({
        "schema": "barchan.benchmark/3", "toolchain": {},
        "contracts": [{ "name": "pool", "language": "barchan", "creation_bytes": rows[0].1, "runtime_bytes": 7 }],
        "targets": { "mandatory": rows.iter().map(row).collect::<Vec<_>>(), "failures": [], "controls": [] },
    })
}

fn deltas(base: &Value, new: &Value) -> Output {
    let tmp = tempfile::tempdir().unwrap();
    let paths = [("base.json", base), ("new.json", new)].map(|(name, report)| {
        let path = tmp.path().join(name);
        std::fs::write(&path, report.to_string()).unwrap();
        path
    });
    Command::new("python3").arg("-I").arg(repo("scripts/gas-deltas.py")).args(paths).output().unwrap()
}

#[test]
fn a_dearer_deployment_is_paid_back_by_whole_calls() {
    // The deployment costs 10 more or less. The calls save 3, save nothing and cost 3 more.
    let base = report(&[("deploy", 50), ("saves", 90), ("same", 90), ("loses", 99)]);
    let calls = |deploy| report(&[("deploy", deploy), ("saves", 87), ("same", 90), ("loses", 102)]);
    let table = |deploy| {
        let out = deltas(&base, &calls(deploy));
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let dearer = table(60);
    for row in [
        "| deploy | subject | 50 | 60 | +10 | 100 | met |  |",
        "| saves | subject | 90 | 87 | -3 | 100 | met | 4 |",
        "| same | subject | 90 | 90 | +0 | 100 | met | never |",
        "| loses | subject | 99 | 102 | +3 | 100 | missed | never |",
        "| pool | 50 → 60 (+10) | 7 → 7 (+0) |",
        "Regressions: 2\n- deploy (subject): +10\n- loses (subject): +3\n",
    ] {
        assert!(dearer.contains(row), "no `{row}` in\n{dearer}");
    }
    let cheaper = table(40);
    for row in ["-3 | 100 | met | none needed |", "+0 | 100 | met | none needed |", "+3 | 100 | missed | until 3 |"] {
        assert!(cheaper.contains(row), "no `{row}` in\n{cheaper}");
    }
}

#[test]
fn reports_of_different_work_are_not_compared() {
    let base = report(&[("deploy", 50), ("call", 90)]);
    type Change = fn(&mut Value);
    let changes: [(Change, &str); 5] = [
        (|row| row["gas"]["solidity"] = json!(99), "call subject: Solidity used 100 gas in the first report and 99"),
        (|row| row["workload"] = json!({ "script": ["other"] }), "call subject: the workloads differ"),
        (|row| row["id"] = json!("other"), "only one report has"),
        (|row| drop(row.as_object_mut().unwrap().remove("gas")), "call subject: a report has no gas"),
        (|row| row["by_work"]["barchan"]["storage"] = json!(1), "the kinds of work change by"),
    ];
    for (change, cause) in changes {
        let mut new = base.clone();
        change(&mut new["targets"]["mandatory"][1]);
        let out = deltas(&base, &new);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(cause), "{cause}: {stderr}");
    }
}

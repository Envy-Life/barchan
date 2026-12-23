//! Structured JSON and Markdown rendering for the RFC 0020 and RFC 0032 benchmark reports.

use std::fmt::Write as _;

use serde::Serialize;
use serde_json::{Value, json};

use super::{
    AccessComparison, BenchmarkReport, Category, Comparison, GasPair, StepComparison, Target, Verdict, Workload,
};
use crate::compat::gas::{Pair, Scope};
use crate::tools::anvil::{Spent, Work};

impl BenchmarkReport {
    /// Serializes the benchmark report as structured JSON.
    pub fn json(&self) -> Value {
        let contracts: Vec<Value> = self
            .contracts
            .iter()
            .map(|c| {
                json!({
                    "name": c.name,
                    "language": c.language,
                    "address": c.address,
                    "creation_bytes": c.creation_bytes,
                    "runtime_bytes": c.runtime_bytes,
                    "creation_sha256": c.creation_sha256,
                    "runtime_sha256": c.runtime_sha256,
                    "deploy_gas": c.deploy_gas,
                })
            })
            .collect();
        let targets = &self.targets;
        let rows = |rows: &[Target]| rows.iter().map(target_json).collect::<Vec<_>>();
        json!({
            "schema": self.schema,
            "toolchain": {
                "solc": self.solc_version,
                "evm_version": self.evm_version,
                "profile": self.profile.name(),
                "optimizer": self.profile.optimizer(),
                "anvil": self.anvil_version,
                "chain_id": self.chain_id,
            },
            "contracts": contracts,
            "harness": {
                "name": self.harness.name,
                "creation_bytes": self.harness.creation_bytes,
                "runtime_bytes": self.harness.runtime_bytes,
                "creation_sha256": self.harness.creation_sha256,
                "runtime_sha256": self.harness.runtime_sha256,
            },
            "targets": {
                "all_met": targets.all_met(),
                "met": targets.count(Verdict::Met),
                "missed": targets.count(Verdict::Missed),
                "unequal": targets.count(Verdict::Unequal),
                "unavailable": targets.count(Verdict::Unavailable),
                "unscored": targets.count(Verdict::Unscored),
                "mandatory": rows(&targets.mandatory),
                "failures": rows(&targets.failures),
                "controls": rows(&targets.controls),
            },
            "comparisons": {
                "pool_over_barchan_tokens": comparison_json(&self.pool_over_barchan_tokens),
                "full_deployment": comparison_json(&self.full_deployment),
            },
        })
    }

    /// Formats the benchmark report as Markdown tables grouped by operation category.
    pub fn markdown(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "# Equivalent-Work Gas Benchmark (RFC 0020, RFC 0032)\n");
        let _ = writeln!(
            out,
            "- **solc:** `{}` (`evmVersion: {}`, `optimizer: {}`, `profile: {}`)",
            self.solc_version,
            self.evm_version,
            self.profile.optimizer(),
            self.profile.name()
        );
        let _ = writeln!(out, "- **Anvil:** `{}` (chain id `{}`)\n", self.anvil_version, self.chain_id);
        let _ = writeln!(out, "## Contract Bytecode and Deployment Gas\n");
        let _ = writeln!(
            out,
            "| Contract | Implementation | Address | Creation (bytes) | Runtime (bytes) | Deploy gas | Creation SHA-256 | Runtime SHA-256 |"
        );
        let _ = writeln!(out, "| --- | --- | --- | ---: | ---: | ---: | --- | --- |");
        for c in &self.contracts {
            let _ = writeln!(
                out,
                "| `{}` | {} | `{}` | {} | {} | {} | `{}` | `{}` |",
                c.name,
                c.language,
                c.address,
                c.creation_bytes,
                c.runtime_bytes,
                c.deploy_gas,
                c.creation_sha256,
                c.runtime_sha256
            );
        }
        self.write_targets(&mut out);
        write_comparison_markdown(
            &mut out,
            "Comparison 1: Barchan Pool vs Solidity ReferencePool (Same Barchan Tokens)",
            &self.pool_over_barchan_tokens,
        );
        write_comparison_markdown(
            &mut out,
            "Comparison 2: Full Barchan Deployment vs Full Solidity Deployment",
            &self.full_deployment,
        );
        out
    }

    fn write_targets(&self, out: &mut String) {
        let t = &self.targets;
        let _ = writeln!(out, "\n## Targets\n");
        let _ = writeln!(
            out,
            "Each mandatory row needs Barchan gas at most Solidity gas, compared exactly. No row offsets another. A case's row stands twice: in `subject` scope only the contract under test is Barchan's and its peers are Solidity's, in `whole` scope every contract that Barchan has is Barchan's."
        );
        let counts = Verdict::ALL.map(|v| format!("{} {}", t.count(v), v.as_str())).join(", ");
        let _ = writeln!(
            out,
            "\nOf {} mandatory rows: {counts}. {}",
            t.mandatory.len(),
            if t.all_met() { "**All targets met.**" } else { "**Targets not met.**" }
        );
        let groups = [("Mandatory row", &t.mandatory), ("Matched failure", &t.failures), ("Control", &t.controls)];
        for (heading, rows) in groups {
            let _ = writeln!(
                out,
                "\n| {heading} | Scope | Workload | Barchan gas | Solidity gas | Delta (B - S) | Ratio (B / S) | Verdict |"
            );
            let _ = writeln!(out, "| --- | --- | --- | ---: | ---: | ---: | ---: | --- |");
            for row in rows {
                let (scope, work, verdict) =
                    (row.scope.name(), workload_markdown(&row.workload), row.verdict().as_str());
                let _ = match &row.measured {
                    Ok(costs) => {
                        let gas = pair_markdown(&costs.receipt);
                        writeln!(out, "| {} | {scope} | {work} | {gas} | {verdict} |", row.label)
                    }
                    Err(why) => {
                        writeln!(out, "| {} | {scope} | {work} | - | - | - | - | {verdict}: {why} |", row.label)
                    }
                };
            }
        }
        self.write_code_sizes(out);
        self.write_work(out);
    }

    /// The code of every deployment that a case makes. The script's contracts stand in the table above it.
    fn write_code_sizes(&self, out: &mut String) {
        let _ = writeln!(out, "\n### Code of the cases' deployments\n");
        let _ = writeln!(out, "| Deployment | Creation bytes (B / S) | Runtime bytes (B / S) |");
        let _ = writeln!(out, "| --- | ---: | ---: |");
        // A deployment runs only its own constructor, so both scopes install the same code.
        for row in self.targets.rows().filter(|row| row.scope == Scope::Subject) {
            let Some(Pair { barchan: b, solidity: s }) = row.measured.as_ref().ok().and_then(|c| c.code.as_ref())
            else {
                continue;
            };
            let _ = writeln!(
                out,
                "| {} | {} / {} | {} / {} |",
                row.label, b.creation_bytes, s.creation_bytes, b.runtime_bytes, s.runtime_bytes
            );
        }
    }

    /// Where the difference of every measured row comes from.
    fn write_work(&self, out: &mut String) {
        let _ = writeln!(
            out,
            "\n### Difference by kind of work\n\nBarchan minus Solidity, from the opcode traces. A row's kinds and its refund add up to its difference in the tables above.\n"
        );
        let kinds = Work::ALL.map(Work::name).join(" | ");
        let _ = writeln!(out, "| Row | Scope | {kinds} | refund |");
        let _ = writeln!(out, "| --- | --- |{}", " ---: |".repeat(Work::ALL.len() + 1));
        for row in self.targets.rows() {
            let Ok(costs) = &row.measured else { continue };
            let kinds = Work::ALL.map(|work| format!("{:+}", costs.spent.map(|s| s.on(work)).delta())).join(" | ");
            let _ = writeln!(out, "| {} | {} | {kinds} | {:+} |", row.label, row.scope.name(), -costs.refund.delta());
        }
    }
}

/// A pair that is compared: both sides, the difference, the rounded ratio and the exact verdict.
fn pair_json(p: &GasPair) -> Value {
    json!({
        "barchan": p.barchan,
        "solidity": p.solidity,
        "delta": p.delta(),
        "ratio": p.ratio(),
        "at_most_reference": p.at_most_reference(),
    })
}

/// A pair that only explains another, such as a refund or the setup, where a ratio means nothing.
fn context_json<T: Serialize>(p: &Pair<T>) -> Value {
    json!({ "barchan": p.barchan, "solidity": p.solidity })
}

fn pair_markdown(p: &GasPair) -> String {
    format!("{} | {} | {:+} | {:.4}x", p.barchan, p.solidity, p.delta(), p.ratio())
}

/// Names the work so that a reader can find it: operations of the script, or a step of a case.
fn workload_markdown(workload: &Workload) -> String {
    match workload {
        Workload::Script(operations) => operations.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>().join(" + "),
        Workload::Case(step) => format!("`{}` step {}", step.case, step.index),
    }
}

fn target_json(t: &Target) -> Value {
    let mut row = json!({
        "id": t.id,
        "label": t.label,
        "scope": t.scope.name(),
        "deployment": t.deployment,
        "workload": match t.workload {
            Workload::Script(operations) => json!({ "script": operations }),
            Workload::Case(step) => json!({ "case": step.case, "step": step.index, "action": step.action }),
        },
        "verdict": t.verdict().as_str(),
    });
    match &t.measured {
        Ok(costs) => {
            row["components"] = json!({ "barchan": costs.barchan, "solidity": costs.solidity });
            row["address"] = json!(costs.address);
            row["gas"] = pair_json(&costs.receipt);
            row["refund"] = context_json(&costs.refund);
            row["by_work"] = context_json(&costs.spent.map(Spent::json));
            if let Some(code) = &costs.code {
                row["code"] = context_json(&code.map(|c| {
                    json!({
                        "creation_bytes": c.creation_bytes,
                        "runtime_bytes": c.runtime_bytes,
                        "creation_sha256": c.creation_sha256,
                        "runtime_sha256": c.runtime_sha256,
                    })
                }));
            }
        }
        Err(why) => row["reason"] = why.to_string().into(),
    }
    row
}

fn operation_json(op: &StepComparison) -> Value {
    json!({
        "id": op.id,
        "label": op.label,
        "category": op.category.as_str(),
        "step_index": op.step_index,
        "line": op.line,
        "text": op.text,
        "address": op.address,
        "success": op.success,
        "receipt": pair_json(&op.receipt),
        "gross": pair_json(&op.gross),
        "refund": context_json(&op.refund),
        "setup": context_json(&op.setup),
    })
}

fn access_json(a: &AccessComparison) -> Value {
    json!({
        "id": a.id,
        "label": a.label,
        "harness": a.harness,
        "address": a.address,
        "outputs": a.words.each_ref().map(ToString::to_string),
        "cold": pair_json(&a.cold),
        "warm": pair_json(&a.warm),
        "receipt": pair_json(&a.receipt),
        "gross": pair_json(&a.gross),
        "refund": context_json(&a.refund),
        "setup": context_json(&a.setup),
    })
}

fn comparison_json(c: &Comparison) -> Value {
    json!({
        "description": c.description,
        "equivalence": {
            "steps_compared": c.equivalence.steps_compared,
            "addresses_matched": c.equivalence.addresses_matched,
            "calldata_matched": c.equivalence.calldata_matched,
            "outcomes_matched": c.equivalence.outcomes_matched,
            "storage_matched": c.equivalence.storage_matched,
            "barchan_checks_passed": c.equivalence.barchan_checks_passed,
            "solidity_checks_passed": c.equivalence.solidity_checks_passed,
            "model_failures": c.equivalence.model_failures,
        },
        "operations": c.operations.iter().map(operation_json).collect::<Vec<_>>(),
        "accesses": c.accesses.iter().map(access_json).collect::<Vec<_>>(),
    })
}

fn write_comparison_markdown(out: &mut String, heading: &str, c: &Comparison) {
    let eq = &c.equivalence;
    let _ = writeln!(out, "\n## {heading}\n\n{}\n", c.description);
    let _ = writeln!(
        out,
        "Equivalence gate: {} steps compared, addresses matched = `{}`, calldata matched = `{}`, outcomes matched = `{}`, storage matched = `{}`, model checks passed = {} (Barchan) / {} (Solidity), failures = `{}`.\n",
        eq.steps_compared,
        eq.addresses_matched,
        eq.calldata_matched,
        eq.outcomes_matched,
        eq.storage_matched,
        eq.barchan_checks_passed,
        eq.solidity_checks_passed,
        eq.model_failures
    );
    let _ = writeln!(
        out,
        "Gas is the receipt's `gasUsed`, after refunds. The refund column shows what clearing storage gave back, so gross gas is their sum. Setup is the receipt gas of the unmeasured transactions since the previous measured one.\n"
    );
    let _ = writeln!(
        out,
        "| Category | Operation | Outcome | Barchan gas | Solidity gas | Delta (B - S) | Ratio (B / S) | Refund (B / S) | Setup (B / S) |"
    );
    let _ = writeln!(out, "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    for category in Category::ALL {
        for op in c.operations.iter().filter(|op| op.category == category) {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {} / {} | {} / {} |",
                category.title(),
                op.label,
                if op.success { "ok" } else { "revert" },
                pair_markdown(&op.receipt),
                op.refund.barchan,
                op.refund.solidity,
                op.setup.barchan,
                op.setup.solidity
            );
        }
    }
    if c.accesses.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "\n### Cold and repeated warm calls in one transaction\n\nThe same harness makes each call twice and measures it with `gasleft()`, before refunds. Both figures include the call's own account access.\n"
    );
    let _ = writeln!(
        out,
        "| Call | Access | Barchan gas | Solidity gas | Delta (B - S) | Ratio (B / S) | Refund (B / S) | Setup (B / S) |"
    );
    let _ = writeln!(out, "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    for a in &c.accesses {
        for (access, gas) in [("cold", &a.cold), ("warm", &a.warm)] {
            let _ = writeln!(
                out,
                "| {} | {access} | {} | {} / {} | {} / {} |",
                a.label,
                pair_markdown(gas),
                a.refund.barchan,
                a.refund.solidity,
                a.setup.barchan,
                a.setup.solidity
            );
        }
    }
}

//! Structured JSON and Markdown rendering for RFC 0020 benchmark reports.

use std::fmt::Write as _;

use serde_json::{Map, Value, json};

use super::{BenchmarkReport, Category, Comparison};
use crate::artifacts;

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
        // `toolchain` names the profile only when it is not the default, so a default report keeps RFC 0020's
        // shape: `optimizer` is `false` there and solc's exact settings object otherwise (RFC 0025).
        let mut toolchain = Map::new();
        toolchain.insert("solc".into(), self.solc_version.clone().into());
        toolchain.insert("evm_version".into(), self.evm_version.clone().into());
        toolchain.insert("optimizer".into(), artifacts::recorded_optimizer(self.profile));
        if let Some(name) = artifacts::recorded_profile(self.profile) {
            toolchain.insert("profile".into(), name.into());
        }
        toolchain.insert("anvil".into(), self.anvil_version.clone().into());
        toolchain.insert("chain_id".into(), self.chain_id.into());
        json!({
            "schema": self.schema,
            "toolchain": toolchain,
            "contracts": contracts,
            "comparisons": {
                "pool_over_rattle_tokens": comparison_json(&self.pool_over_rattle_tokens),
                "full_deployment": comparison_json(&self.full_deployment),
            },
        })
    }

    /// Formats the benchmark report as Markdown tables grouped by operation category.
    pub fn markdown(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "# RFC 0020 Equivalent-Work Gas Benchmark");
        let _ = writeln!(out);
        let profile = match artifacts::recorded_profile(self.profile) {
            None => String::new(),
            Some(name) => format!(", `profile: {name}`"),
        };
        let _ = writeln!(
            out,
            "- **solc:** `{}` (`evmVersion: {}`, `optimizer: {}`{profile})",
            self.solc_version,
            self.evm_version,
            artifacts::recorded_optimizer(self.profile)
        );
        let _ = writeln!(out, "- **Anvil:** `{}` (chain id `{}`)", self.anvil_version, self.chain_id);
        let _ = writeln!(out);
        let _ = writeln!(out, "## Contract Bytecode and Deployment Gas");
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "| Contract | Implementation | Creation (bytes) | Runtime (bytes) | Deploy gas | Creation SHA-256 | Runtime SHA-256 |"
        );
        let _ = writeln!(out, "| --- | --- | ---: | ---: | ---: | --- | --- |");
        for c in &self.contracts {
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | {} | `{}` | `{}` |",
                c.name,
                c.language,
                c.creation_bytes,
                c.runtime_bytes,
                c.deploy_gas,
                c.creation_sha256,
                c.runtime_sha256
            );
        }
        write_comparison_markdown(
            &mut out,
            "Comparison 1: Rattle Pool vs Solidity ReferencePool (Same Rattle Tokens)",
            &self.pool_over_rattle_tokens,
        );
        write_comparison_markdown(
            &mut out,
            "Comparison 2: Full Rattle Deployment vs Full Solidity Deployment",
            &self.full_deployment,
        );
        out
    }
}

fn comparison_json(c: &Comparison) -> Value {
    let operations: Vec<Value> = c
        .operations
        .iter()
        .map(|op| {
            json!({
                "id": op.id,
                "label": op.label,
                "category": op.category.as_str(),
                "step_index": op.step_index,
                "line": op.line,
                "text": op.text,
                "expected_success": op.expected_success,
                "rattle_gas": op.rattle_gas,
                "solidity_gas": op.solidity_gas,
                "delta": op.delta,
                "ratio": op.ratio,
            })
        })
        .collect();
    json!({
        "description": c.description,
        "equivalence": {
            "steps_compared": c.equivalence.steps_compared,
            "addresses_matched": c.equivalence.addresses_matched,
            "calldata_matched": c.equivalence.calldata_matched,
            "outcomes_matched": c.equivalence.outcomes_matched,
            "rattle_checks_passed": c.equivalence.rattle_checks_passed,
            "solidity_checks_passed": c.equivalence.solidity_checks_passed,
            "model_failures": c.equivalence.model_failures,
        },
        "operations": operations,
    })
}

fn write_comparison_markdown(out: &mut String, heading: &str, c: &Comparison) {
    let _ = writeln!(out);
    let _ = writeln!(out, "## {heading}");
    let _ = writeln!(out);
    let _ = writeln!(out, "{}", c.description);
    let _ = writeln!(out);
    let eq = &c.equivalence;
    let _ = writeln!(
        out,
        "Equivalence gate: {} steps compared, addresses matched = `{}`, calldata matched = `{}`, outcomes matched = `{}`, model checks passed = {} (Rattle) / {} (Solidity), failures = `{}`.",
        eq.steps_compared,
        eq.addresses_matched,
        eq.calldata_matched,
        eq.outcomes_matched,
        eq.rattle_checks_passed,
        eq.solidity_checks_passed,
        eq.model_failures
    );
    let _ = writeln!(out);
    let _ =
        writeln!(out, "| Category | Operation | Outcome | Rattle gas | Solidity gas | Delta (R - S) | Ratio (R / S) |");
    let _ = writeln!(out, "| --- | --- | --- | ---: | ---: | ---: | ---: |");
    for category in Category::ALL {
        for op in c.operations.iter().filter(|op| op.category == category) {
            let outcome = if op.expected_success { "ok" } else { "revert" };
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {} | {:+} | {:.4}x |",
                category.title(),
                op.label,
                outcome,
                op.rattle_gas,
                op.solidity_gas,
                op.delta,
                op.ratio
            );
        }
    }
}

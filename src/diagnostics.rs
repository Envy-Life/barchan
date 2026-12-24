//! Structured diagnostics, stable exit codes, and report envelopes for human and machine consumers (RFC 0023).

use std::borrow::Cow;
use std::fmt::{self, Write as _};
use std::path::Path;

use serde_json::{Value, json};

use crate::lang::source::{LangError, Place};
use crate::tools::bazel::BuildFailure;

/// JSON schema identifier for command diagnostic and result envelopes.
pub const SCHEMA: &str = "barchan.diagnostic/1";

/// JSON schema identifier for newline-delimited watch-mode events.
pub const WATCH_EVENT_SCHEMA: &str = "barchan.watch-event/1";

/// Note explaining the scope of Lean bytecode proofs in every verification layer report.
pub const LEAN_NOTE: &str = "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`.";

/// Maximum number of relevant lines kept in a Bazel/Rattle diagnostic excerpt.
/// It holds a proof failure of several goals whole, since `blame` replaces Rattle's own headline and location.
const MAX_EXCERPT_LINES: usize = 200;

/// Substrings indicating an exported MIR file does not match its verdict-checked theorem.
const MIR_MISMATCH_PATTERNS: &[&str] = &[
    "differs from the mir that the verdict checked",
    "isn't a file of mir that a verdict wrote",
    "doesn't cover the theorem of",
    "barchan needs every proof checked here",
];

/// Substrings indicating a crate or dependency lacks required Rattle proof providers.
const UNPROVED_PATTERNS: &[&str] = &["mandatory providers", "which isn't proved", "lists unproved modules"];

/// Output presentation format selected on the CLI.
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum OutputFormat {
    /// Concise, multi-line text for interactive terminal sessions.
    Human,
    /// Structured JSON conforming to [`SCHEMA`] or [`WATCH_EVENT_SCHEMA`].
    Json,
}

/// Stable error categories with deterministic CLI exit codes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Category {
    /// Invalid CLI arguments, flags, or command usage.
    Usage,
    /// A required external binary could not be executed or found.
    MissingTool,
    /// An external binary or compiler hash does not match the pinned release.
    MismatchedTool,
    /// Toolchain setup, submodule checkout, or Bazel module preflight failed.
    ToolchainConfig,
    /// Lexing, parsing, or type-checking failed on source or contract declarations.
    SyntaxError,
    /// A program (`contract.barchan`) does not compile: its syntax, names, types or items are wrong (RFC 0030).
    ProgramError,
    /// Contract configuration, declaration resolution, or test input files are invalid.
    ConfigError,
    /// Rattle source proof, verdict binding, or proof-provider check failed.
    ProofFailure,
    /// Rattle guard proof failed because the EVM guard admits inputs outside `requires`.
    GuardProofFailure,
    /// MIR validation rejected an unsupported operation, type, or control-flow shape.
    ValidationError,
    /// Yul code generation or `solc` compilation failed.
    CodegenError,
    /// Host interpreter run or Anvil EVM test assertions failed.
    TestFailure,
    /// Project initialization refused to overwrite conflicting user files.
    InitConflict,
    /// Artifact publication or verification refused an unsafe overwrite or tampered file.
    ArtifactConflict,
    /// `fmt --check` found a file that `fmt` would lay out differently.
    Unformatted,
    /// A build, the executed code and the sources on disk do not belong together, so no source location would be true.
    StaleSourceMap,
    /// The published build does not match the current sources, or skipped the proof, so it must not be tested.
    StaleArtifacts,
    /// A project would read a file or use a tool that its workspace's `barchan.lock` doesn't vouch for (RFC 0031).
    LockMismatch,
    /// Unexpected internal or I/O error not covered by a specific category.
    InternalError,
}

impl Category {
    /// Every error category in declaration order.
    pub const ALL: [Category; 19] = [
        Category::Usage,
        Category::MissingTool,
        Category::MismatchedTool,
        Category::ToolchainConfig,
        Category::SyntaxError,
        Category::ProgramError,
        Category::ConfigError,
        Category::ProofFailure,
        Category::GuardProofFailure,
        Category::ValidationError,
        Category::CodegenError,
        Category::TestFailure,
        Category::InitConflict,
        Category::ArtifactConflict,
        Category::Unformatted,
        Category::StaleSourceMap,
        Category::StaleArtifacts,
        Category::LockMismatch,
        Category::InternalError,
    ];

    /// Returns the stable `snake_case` category identifier for JSON and human output.
    pub fn as_str(self) -> &'static str {
        match self {
            Category::Usage => "usage",
            Category::MissingTool => "missing_tool",
            Category::MismatchedTool => "mismatched_tool",
            Category::ToolchainConfig => "toolchain_config",
            Category::SyntaxError => "syntax_error",
            Category::ProgramError => "program_error",
            Category::ConfigError => "config_error",
            Category::ProofFailure => "proof_failure",
            Category::GuardProofFailure => "guard_proof_failure",
            Category::ValidationError => "validation_error",
            Category::CodegenError => "codegen_error",
            Category::TestFailure => "test_failure",
            Category::InitConflict => "init_conflict",
            Category::ArtifactConflict => "artifact_conflict",
            Category::Unformatted => "unformatted",
            Category::StaleSourceMap => "stale_source_map",
            Category::StaleArtifacts => "stale_artifacts",
            Category::LockMismatch => "lock_mismatch",
            Category::InternalError => "internal_error",
        }
    }

    /// Returns the stable process exit code associated with this error category.
    pub fn exit_code(self) -> u8 {
        match self {
            Category::InternalError => 1,
            Category::Usage => 2,
            Category::MissingTool | Category::MismatchedTool | Category::ToolchainConfig => 3,
            Category::SyntaxError | Category::ProgramError | Category::ConfigError | Category::Unformatted => 4,
            Category::ProofFailure | Category::GuardProofFailure => 5,
            Category::ValidationError => 6,
            Category::CodegenError => 7,
            Category::TestFailure => 8,
            Category::InitConflict => 9,
            Category::ArtifactConflict => 10,
            Category::StaleSourceMap => 11,
            Category::StaleArtifacts => 11,
            Category::LockMismatch => 12,
        }
    }
}

/// Pipeline stages where a command or failure can occur.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    /// Project scaffolding (`init`).
    Init,
    /// Toolchain diagnostics (`doctor`).
    Doctor,
    /// Project and artifact status inspection (`status`).
    Status,
    /// Toolchain binary discovery, version checks, and Bazel preflight.
    Toolchain,
    /// Reading and resolving `CONTRACT`, `EVM.json`, and project metadata.
    Config,
    /// Proving the Rattle crate and its dependencies.
    SourceProof,
    /// Exporting and verifying the verdict-checked MIR.
    MirExport,
    /// Validating exported MIR against the supported EVM subset.
    Validation,
    /// Proving that EVM input guards lie inside each function's precondition.
    GuardProof,
    /// Lowering MIR and contract plans into ABI and Yul.
    Codegen,
    /// Compiling Yul or Solidity with `solc`.
    Solc,
    /// Staging and atomically publishing the artifact directory.
    Publication,
    /// Executing exported functions in Rattle's host interpreter.
    HostRun,
    /// Deploying and checking bytecode on a disposable Anvil node.
    EvmTest,
    /// Running the author's Foundry tests on the published build (`client-test`).
    ClientTest,
    /// Packaging portable verification evidence (`evidence`).
    Evidence,
    /// Independently reproducing and verifying claims (`verify`).
    Verify,
    /// Watching project inputs for incremental rebuilds.
    Watch,
    /// Laying out source files (`fmt`).
    Format,
    /// Serving an editor (`lsp`).
    Editor,
    /// Resolving an execution trace to source (`debug`).
    Debug,
}

impl Stage {
    /// Every pipeline stage in declaration order.
    pub const ALL: [Stage; 21] = [
        Stage::Init,
        Stage::Doctor,
        Stage::Status,
        Stage::Toolchain,
        Stage::Config,
        Stage::SourceProof,
        Stage::MirExport,
        Stage::Validation,
        Stage::GuardProof,
        Stage::Codegen,
        Stage::Solc,
        Stage::Publication,
        Stage::HostRun,
        Stage::EvmTest,
        Stage::ClientTest,
        Stage::Evidence,
        Stage::Verify,
        Stage::Watch,
        Stage::Format,
        Stage::Editor,
        Stage::Debug,
    ];

    /// Returns the stable `snake_case` stage identifier.
    pub fn as_str(self) -> &'static str {
        match self {
            Stage::Init => "init",
            Stage::Doctor => "doctor",
            Stage::Status => "status",
            Stage::Toolchain => "toolchain",
            Stage::Config => "config",
            Stage::SourceProof => "source_proof",
            Stage::MirExport => "mir_export",
            Stage::Validation => "validation",
            Stage::GuardProof => "guard_proof",
            Stage::Codegen => "codegen",
            Stage::Solc => "solc",
            Stage::Publication => "publication",
            Stage::HostRun => "host_run",
            Stage::EvmTest => "evm_test",
            Stage::ClientTest => "client_test",
            Stage::Evidence => "evidence",
            Stage::Verify => "verify",
            Stage::Watch => "watch",
            Stage::Format => "format",
            Stage::Editor => "editor",
            Stage::Debug => "debug",
        }
    }
}

/// Source file location for a diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    /// Path to the offending source or configuration file.
    pub file: String,
    /// 1-indexed line number, when known.
    pub line: Option<usize>,
    /// 1-indexed column number, when known.
    pub column: Option<usize>,
}

impl Location {
    /// Serializes this location as a JSON object.
    pub fn json(&self) -> Value {
        json!({
            "file": self.file,
            "line": self.line,
            "column": self.column,
        })
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.line, self.column) {
            (Some(line), Some(col)) => write!(f, "{}:{line}:{col}", self.file),
            (Some(line), None) => write!(f, "{}:{line}", self.file),
            (None, _) => f.write_str(&self.file),
        }
    }
}

/// A second place in the source that explains a diagnostic, such as the returned expression that breaks a promise.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Related {
    /// Where to look.
    pub location: Location,
    /// What is there and how it bears on the failure.
    pub message: String,
}

impl Related {
    /// Serializes this related location as a JSON object.
    pub fn json(&self) -> Value {
        json!({ "location": self.location.json(), "message": self.message })
    }
}

/// Structured failure diagnostic carrying category, stage, location, obligation, cause, and recovery guidance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// Stable error category determining the exit code.
    pub category: Category,
    /// Pipeline stage where the failure occurred.
    pub stage: Stage,
    /// Concise summary of the failure.
    pub message: String,
    /// Source file and position, when available.
    pub location: Option<Location>,
    /// Other source positions that take part in the failure, most relevant first.
    pub related: Vec<Related>,
    /// Failing proof goal or specification obligation, when applicable.
    pub obligation: Option<String>,
    /// Underlying error text preserved for operators and downstream checks.
    pub cause: String,
    /// Concrete step the author can take to resolve the error.
    pub next_action: String,
    /// Optional structured metadata such as Bazel target, goals, or raw excerpt.
    pub details: Option<Value>,
}

impl Diagnostic {
    /// Creates a diagnostic whose initial `cause` equals `message`, with optional fields unset.
    pub fn new(category: Category, stage: Stage, message: impl Into<String>, next_action: impl Into<String>) -> Self {
        let message = message.into();
        Self {
            category,
            stage,
            cause: message.clone(),
            message,
            location: None,
            related: Vec::new(),
            obligation: None,
            next_action: next_action.into(),
            details: None,
        }
    }

    /// Sets the source location attached to this diagnostic.
    pub fn with_location(mut self, location: Option<Location>) -> Self {
        self.location = location;
        self
    }

    /// Sets the failing proof obligation attached to this diagnostic.
    pub fn with_obligation(mut self, obligation: Option<String>) -> Self {
        self.obligation = obligation;
        self
    }

    /// Overrides the underlying `cause` text while preserving `message`.
    pub fn with_cause(mut self, cause: impl Into<String>) -> Self {
        self.cause = cause.into();
        self
    }

    /// Attaches structured JSON metadata to this diagnostic.
    pub fn with_details(mut self, details: Option<Value>) -> Self {
        self.details = details;
        self
    }

    /// Strips a staged workspace `prefix` (for example `gen/project/my_counter`) from `message`, `cause`, and `location.file`.
    pub fn remap_prefix(&mut self, prefix: &str) {
        let trimmed = prefix.trim_end_matches('/');
        if trimmed.is_empty() {
            return;
        }
        if let Cow::Owned(remapped) = remap_text(&self.message, Some(trimmed)) {
            self.message = remapped;
        }
        if let Cow::Owned(remapped) = remap_text(&self.cause, Some(trimmed)) {
            self.cause = remapped;
        }
        for loc in self.location.iter_mut().chain(self.related.iter_mut().map(|r| &mut r.location)) {
            if let Cow::Owned(remapped) = remap_text(&loc.file, Some(trimmed)) {
                loc.file = remapped;
            }
        }
    }

    /// Serializes this diagnostic as a JSON object.
    pub fn json(&self) -> Value {
        json!({
            "category": self.category.as_str(),
            "stage": self.stage.as_str(),
            "message": self.message,
            "location": self.location.as_ref().map(Location::json),
            "related": self.related.iter().map(Related::json).collect::<Vec<_>>(),
            "obligation": self.obligation,
            "cause": self.cause,
            "next_action": self.next_action,
            "details": self.details,
        })
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.cause.is_empty() || self.cause == self.message {
            f.write_str(&self.message)
        } else {
            write!(f, "{}: {}", self.message, self.cause)
        }
    }
}

impl std::error::Error for Diagnostic {}

/// A failure whose origin knows its category, whatever command meets it. [`classify_error`] adds that command's stage,
/// unless the origin knows that too.
///
/// As the context of another error, it decides the category in place of that error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KnownFailure {
    category: Category,
    stage: Option<Stage>,
    message: String,
    next_action: String,
}

impl KnownFailure {
    pub(crate) fn new(category: Category, message: impl Into<String>, next_action: impl Into<String>) -> Self {
        Self { category, stage: None, message: message.into(), next_action: next_action.into() }
    }

    /// The caller named something that is missing or that this command can't read.
    pub fn config(message: impl Into<String>, next_action: impl Into<String>) -> Self {
        Self::new(Category::ConfigError, message, next_action)
    }

    /// Files on disk are not what a build left, or must not be replaced.
    pub fn conflict(message: impl Into<String>, next_action: impl Into<String>) -> Self {
        Self::new(Category::ArtifactConflict, message, next_action)
    }

    /// Names the stage that failed, for a step that a command runs as part of another stage.
    pub fn at(mut self, stage: Stage) -> Self {
        self.stage = Some(stage);
        self
    }

    /// The message and what to do about it, for a report that is not a failure.
    pub fn advice(&self) -> String {
        format!("{}. {}", self.message, self.next_action)
    }

    /// Adds the reason to the message.
    pub fn because(mut self, reason: impl fmt::Display) -> Self {
        let _ = write!(self.message, ": {reason}");
        self
    }
}

impl fmt::Display for KnownFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for KnownFailure {}

/// Records which distinct verification layers a command actually ran (RFC 0023).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationLayer {
    /// Whether Rattle source, verdict, and guard proofs were checked.
    pub checked_build: bool,
    /// Whether bytecode was translated directly from MIR without checking proofs.
    pub unchecked_translation: bool,
    /// Whether exported functions were evaluated in Rattle's host interpreter.
    pub host_run: bool,
    /// Whether deployed bytecode was exercised against an oracle on loopback Anvil.
    pub evm_test: bool,
    /// Lean proof status reported by this command (defaults to `"none"`).
    pub lean_proof: &'static str,
}

impl Default for VerificationLayer {
    fn default() -> Self {
        Self::none()
    }
}

impl VerificationLayer {
    /// No verification layers ran (for example `init`, `doctor`, or `status`).
    pub const fn none() -> Self {
        Self {
            checked_build: false,
            unchecked_translation: false,
            host_run: false,
            evm_test: false,
            lean_proof: "none",
        }
    }

    /// A checked Rattle build (`build`) without EVM execution.
    pub const fn checked_build() -> Self {
        Self { checked_build: true, unchecked_translation: false, host_run: false, evm_test: false, lean_proof: "none" }
    }

    /// Direct MIR translation (`translate`) without checking any Rattle proof.
    pub const fn unchecked_translation() -> Self {
        Self { checked_build: false, unchecked_translation: true, host_run: false, evm_test: false, lean_proof: "none" }
    }

    /// A checked build followed by Anvil EVM testing and optional host interpreter runs.
    pub const fn checked_test(host_run: bool) -> Self {
        Self { checked_build: true, unchecked_translation: false, host_run, evm_test: true, lean_proof: "none" }
    }

    /// Anvil EVM testing on prebuilt artifacts without running Rattle (`test-artifacts` / `test-deployments`).
    pub const fn evm_only_test() -> Self {
        Self { checked_build: false, unchecked_translation: false, host_run: false, evm_test: true, lean_proof: "none" }
    }

    /// Serializes this verification layer with the scope note for Lean runtime proofs.
    pub fn json(&self) -> Value {
        json!({
            "checked_build": self.checked_build,
            "unchecked_translation": self.unchecked_translation,
            "host_run": self.host_run,
            "evm_test": self.evm_test,
            "lean_proof": self.lean_proof,
            "lean_note": LEAN_NOTE,
        })
    }
}

/// Pinned tool versions recorded in diagnostic and result envelopes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolVersions {
    /// Package version of `barchan`.
    pub barchan: &'static str,
    /// Pinned Git revision of `vendor/rattle`.
    pub rattle_revision: &'static str,
    /// Pinned `solc` version string.
    pub solc: &'static str,
    /// Pinned `anvil` version string.
    pub anvil: &'static str,
    /// Pinned Bazel version string from `.bazelversion`.
    pub bazel: String,
}

impl ToolVersions {
    /// Serializes these pinned tool versions as a JSON object.
    pub fn json(&self) -> Value {
        json!({
            "barchan": self.barchan,
            "rattle_revision": self.rattle_revision,
            "solc": self.solc,
            "anvil": self.anvil,
            "bazel": self.bazel,
        })
    }
}

/// Status of published artifacts relative to current project inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArtifactReport {
    /// Freshness state: `"absent"`, `"current"`, or `"stale"`.
    pub status: &'static str,
    /// Path to the published artifact directory, when present or known.
    pub dir: Option<String>,
    /// Recorded `proof.status` from `build.json` (for example `"proved"` or `"unchecked"`).
    pub proof_status: Option<String>,
    /// Project inputs whose digest differs from the published `build.json`.
    pub changed_inputs: Vec<String>,
    /// Whether a previously published build was left untouched after a failure.
    pub preserved: bool,
    /// For a program, what its proof status leaves unproved.
    pub unproved: Option<String>,
    /// For a build of another version of Barchan, what to do about it.
    pub outdated: Option<String>,
}

impl ArtifactReport {
    /// Builds a fresh `"current"` artifact report for a newly published directory.
    pub fn current(dir: &Path, proof_status: &str) -> Self {
        Self {
            status: "current",
            dir: Some(dir.display().to_string()),
            proof_status: Some(proof_status.to_owned()),
            changed_inputs: Vec::new(),
            preserved: false,
            unproved: None,
            outdated: None,
        }
    }

    /// Serializes this artifact status report as a JSON object.
    pub fn json(&self) -> Value {
        let mut v = json!({
            "status": self.status,
            "dir": self.dir,
            "proof_status": self.proof_status,
            "changed_inputs": self.changed_inputs,
            "preserved": self.preserved,
        });
        if let Some(unproved) = &self.unproved {
            v["unproved"] = unproved.as_str().into();
        }
        if let Some(outdated) = &self.outdated {
            v["outdated"] = outdated.as_str().into();
        }
        v
    }

    /// Formats a single-line human summary of artifact freshness, or `None` when no artifacts exist.
    pub fn human_line(&self) -> Option<String> {
        if self.status == "absent" && !self.preserved {
            return None;
        }
        let mut parts = Vec::new();
        if self.status == "stale" && self.preserved {
            if let Some(dir) = &self.dir {
                parts.push(format!("previous build at {dir} preserved (stale)"));
            } else {
                parts.push("previous build preserved (stale)".to_owned());
            }
        } else if let Some(dir) = &self.dir {
            parts.push(format!("{} at {dir}", self.status));
        } else {
            parts.push(self.status.to_owned());
        }
        let mut meta = Vec::new();
        if let Some(proof) = &self.proof_status {
            meta.push(format!("proof: {proof}"));
        }
        meta.extend(self.unproved.clone());
        meta.extend(self.outdated.clone());
        if !self.changed_inputs.is_empty() {
            meta.push(format!("changed: {}", self.changed_inputs.join(", ")));
        }
        if !meta.is_empty() {
            parts.push(format!("[{}]", meta.join("; ")));
        }
        Some(parts.join(" "))
    }
}

/// Top-level JSON report envelope for CLI commands and watch-mode events.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    /// Subcommand name that produced this report.
    pub command: String,
    /// Whether the command succeeded.
    pub ok: bool,
    /// Process exit code (`0` on success, or [`Category::exit_code`] on failure).
    pub exit_code: u8,
    /// Verification layers executed by this command.
    pub verification_layer: VerificationLayer,
    /// Pinned toolchain versions.
    pub tools: ToolVersions,
    /// Published artifact freshness report, when applicable.
    pub artifacts: Option<ArtifactReport>,
    /// Command-specific structured payload on success.
    pub result: Option<Value>,
    /// Structured diagnostic payload on failure.
    pub diagnostic: Option<Diagnostic>,
}

impl Report {
    /// Builds a successful command report with exit code `0`.
    pub fn success(
        command: impl Into<String>,
        verification_layer: VerificationLayer,
        tools: ToolVersions,
        artifacts: Option<ArtifactReport>,
        result: Value,
    ) -> Self {
        Self {
            command: command.into(),
            ok: true,
            exit_code: 0,
            verification_layer,
            tools,
            artifacts,
            result: Some(result),
            diagnostic: None,
        }
    }

    /// Builds a failed command report whose exit code comes from `diag.category`.
    pub fn failure(
        command: impl Into<String>,
        tools: ToolVersions,
        artifacts: Option<ArtifactReport>,
        diag: Diagnostic,
    ) -> Self {
        Self {
            command: command.into(),
            ok: false,
            exit_code: diag.category.exit_code(),
            verification_layer: VerificationLayer::none(),
            tools,
            artifacts,
            result: None,
            diagnostic: Some(diag),
        }
    }

    /// Serializes this report under [`SCHEMA`].
    pub fn json(&self) -> Value {
        let mut map = serde_json::Map::new();
        map.insert("schema".to_owned(), Value::String(SCHEMA.to_owned()));
        self.insert_common_fields(&mut map);
        Value::Object(map)
    }

    /// Serializes this report as a watch-mode event under [`WATCH_EVENT_SCHEMA`].
    pub fn watch_event_json(&self, sequence: u64, input_digest: &str, elapsed_ms: u64) -> Value {
        let mut map = serde_json::Map::new();
        map.insert("schema".to_owned(), Value::String(WATCH_EVENT_SCHEMA.to_owned()));
        map.insert("sequence".to_owned(), Value::from(sequence));
        map.insert("input_digest".to_owned(), Value::String(input_digest.to_owned()));
        map.insert("elapsed_ms".to_owned(), Value::from(elapsed_ms));
        self.insert_common_fields(&mut map);
        Value::Object(map)
    }

    fn insert_common_fields(&self, map: &mut serde_json::Map<String, Value>) {
        map.insert("command".to_owned(), Value::String(self.command.clone()));
        map.insert("ok".to_owned(), Value::Bool(self.ok));
        map.insert("exit_code".to_owned(), Value::from(self.exit_code));
        map.insert("verification_layer".to_owned(), self.verification_layer.json());
        map.insert("tools".to_owned(), self.tools.json());
        map.insert("artifacts".to_owned(), self.artifacts.as_ref().map_or(Value::Null, ArtifactReport::json));
        map.insert("result".to_owned(), self.result.clone().unwrap_or(Value::Null));
        map.insert("diagnostic".to_owned(), self.diagnostic.as_ref().map_or(Value::Null, Diagnostic::json));
    }
}

/// Formats a diagnostic and optional artifact report into concise multi-line stderr text.
pub fn format_human_error(diag: &Diagnostic, artifacts: Option<&ArtifactReport>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "error[{}] (stage: {}): {}", diag.category.as_str(), diag.stage.as_str(), diag.message);
    if let Some(loc) = &diag.location {
        let _ = writeln!(out, "  at: {loc}");
    }
    for related in &diag.related {
        let _ = writeln!(out, "  see: {}: {}", related.location, related.message);
    }
    if let Some(obligation) = &diag.obligation {
        let _ = writeln!(out, "  obligation: {obligation}");
    }
    if !diag.cause.is_empty() && diag.cause != diag.message {
        let mut lines = diag.cause.lines();
        if let Some(first) = lines.next() {
            let _ = writeln!(out, "  cause: {first}");
        }
        for line in lines {
            let _ = writeln!(out, "         {line}");
        }
    }
    if let Some(line) = artifacts.and_then(ArtifactReport::human_line) {
        let _ = writeln!(out, "  artifacts: {line}");
    }
    if !diag.next_action.is_empty() {
        let _ = writeln!(out, "  next: {}", diag.next_action);
    }
    out
}

/// Extracts the first source file location from compiler, declaration, or tool output.
///
/// Recognizes `--> file:line:col`, `file: line:col:`, `file:line:col:`, and `file:line:`, while ignoring
/// URLs such as `http://127.0.0.1:8545` and Bazel labels such as `//examples/counter:evm`.
pub fn extract_location(text: &str) -> Option<Location> {
    // Pass 1: Rust/Rattle diagnostic pointer (`--> path:line:col`) takes priority over Bazel wrapper lines.
    for line in text.lines() {
        if let Some((_, rest)) = line.split_once("--> ")
            && let Some(token) = rest.split_whitespace().next()
            && let Some(loc) = parse_colon_location(token.trim_end_matches(':'), true)
        {
            return Some(loc);
        }
    }

    // Pass 2: Inline `file: line:col:`, `file:line:col:`, or `file:line:` references.
    for line in text.lines() {
        if let Some(loc) = parse_spaced_location(line) {
            return Some(loc);
        }
        for raw_token in line.split_whitespace() {
            let token = trim_token_delimiters(raw_token);
            if token.is_empty() {
                continue;
            }
            let has_trailing_colon = token.ends_with(':');
            let body = token.trim_end_matches(':');
            if let Some(loc) = parse_colon_location(body, false)
                && (loc.column.is_some() || has_trailing_colon)
            {
                return Some(loc);
            }
        }
    }
    None
}

/// Classifies a single `barchan doctor` check failure into a toolchain error category.
pub fn classify_doctor_check(err_text: &str, is_tool: bool) -> Category {
    let lower = err_text.to_ascii_lowercase();
    if is_tool && contains_any(&lower, &["could not run", "no such file", "is missing", "not found"]) {
        return Category::MissingTool;
    }
    if contains_any(&lower, &["requires solc", "is not anvil", "is not forge", "reports `", "is at "]) {
        return Category::MismatchedTool;
    }
    Category::ToolchainConfig
}

struct ClassifyRule {
    matches: fn(&str, Stage) -> bool,
    category: Category,
    resolve_stage: fn(&str, Stage) -> Stage,
    next_action: &'static str,
}

// Precedence is significant: toolchain checks precede init conflicts, proof failures precede
// codegen/syntax/validation/config heuristics, and test failures precede CLI usage fallbacks.
const CLASSIFY_RULES: &[ClassifyRule] = &[
    ClassifyRule {
        matches: is_missing_tool,
        category: Category::MissingTool,
        resolve_stage: |_, s| toolchain_stage(s),
        next_action: "Install the missing tool or pass its path via --solc/--anvil/--bazel (or BARCHAN_*), then run `barchan doctor`.",
    },
    ClassifyRule {
        matches: |l, _| is_mismatched_tool(l),
        category: Category::MismatchedTool,
        resolve_stage: |_, s| toolchain_stage(s),
        next_action: "Install the pinned tool version reported by `barchan doctor`, or run `scripts/setup-toolchain.sh`.",
    },
    ClassifyRule {
        matches: is_toolchain_config,
        category: Category::ToolchainConfig,
        resolve_stage: |_, s| toolchain_stage(s),
        next_action: "Run `scripts/setup-toolchain.sh` (and `git submodule update --init` if vendor/rattle is missing), then verify with `barchan doctor`.",
    },
    ClassifyRule {
        matches: is_init_conflict,
        category: Category::InitConflict,
        resolve_stage: |_, _| Stage::Init,
        next_action: "Choose an empty directory or move the conflicting files before running `barchan init`.",
    },
    ClassifyRule {
        matches: |l, _| l.contains("could not publish "),
        category: Category::InternalError,
        resolve_stage: |_, _| Stage::Publication,
        next_action: "Check write permissions and disk space for the `--out` directory, then re-run the command.",
    },
    ClassifyRule {
        matches: is_guard_proof_failure,
        category: Category::GuardProofFailure,
        resolve_stage: |_, _| Stage::GuardProof,
        next_action: "Align the function's `requires` precondition with the inputs admitted by the EVM guard, then re-run `barchan build`.",
    },
    ClassifyRule {
        matches: |l, _| is_source_proof_failure(l),
        category: Category::ProofFailure,
        resolve_stage: |l, s| {
            if contains_any(l, &["differs from the mir", "file of mir"]) { Stage::MirExport } else { s }
        },
        next_action: "Inspect the failing specification or proof in `src/` and `proofs/`, update the implementation or proof, and re-run `barchan build`.",
    },
    ClassifyRule {
        matches: |l, _| is_solc_or_codegen_error(l),
        category: Category::CodegenError,
        resolve_stage: |l, s| if l.contains("solc") { Stage::Solc } else { s },
        next_action: "Inspect the generated Yul or Solidity error above and verify the contract declaration and pinned `solc`.",
    },
    ClassifyRule {
        matches: |l, _| is_config_syntax_error(l),
        category: Category::SyntaxError,
        resolve_stage: |_, s| s,
        next_action: "Fix the syntax error at the reported location and re-run the command.",
    },
    ClassifyRule {
        matches: |l, _| is_validation_error(l),
        category: Category::ValidationError,
        resolve_stage: |_, _| Stage::Validation,
        next_action: "Rewrite the exported function to stay within the supported barchan MIR subset, then re-run `barchan build`.",
    },
    ClassifyRule {
        matches: |l, _| is_config_error(l),
        category: Category::ConfigError,
        resolve_stage: |_, s| if s == Stage::Codegen { Stage::Config } else { s },
        next_action: "Check `CONTRACT`, `EVM.json`, and exported function signatures so declarations and exports match.",
    },
    ClassifyRule {
        matches: |l, s| s == Stage::ClientTest && l.starts_with("client tests failed"),
        category: Category::TestFailure,
        resolve_stage: |_, s| s,
        next_action: "Decide whether the contract or the test in `test/` is wrong, change that one, and run `barchan build` and `barchan client-test` again. For a `.barchan` program or a `CONTRACT` crate, `barchan debug` can trace the failure to its source: see docs/debugging.md.",
    },
    ClassifyRule {
        matches: |l, s| s == Stage::ClientTest && l.starts_with("client tests did not run"),
        category: Category::TestFailure,
        resolve_stage: |_, s| s,
        next_action: "Fix what Forge reports above in `foundry.toml` or `test/`, then run `barchan client-test` again.",
    },
    ClassifyRule {
        matches: is_test_failure,
        category: Category::TestFailure,
        resolve_stage: |_, s| s,
        next_action: "Inspect the failing test cases against `ORACLE`/`SCENARIOS`/`VECTORS`, fix the contract or test expectation, and re-run `barchan test`.",
    },
    ClassifyRule {
        matches: |l, _| is_usage_error(l),
        category: Category::Usage,
        resolve_stage: |_, s| s,
        next_action: "Check the command arguments and file paths with `barchan --help`.",
    },
];

/// A program's compile error. Paths are relative to the program's directory.
fn program_error(stage: Stage, e: &LangError) -> Diagnostic {
    let location = |at: &Place| Location { file: at.path.clone(), line: Some(at.line), column: Some(at.column) };
    let notes: Vec<Value> = e
        .notes
        .iter()
        .map(|(at, text)| {
            let mut v = location(at).json();
            v["message"] = text.as_str().into();
            v
        })
        .collect();
    Diagnostic::new(
        Category::ProgramError,
        stage,
        e.message.clone(),
        "Fix the program at the reported location, then re-run the command. docs/language.md defines the language.",
    )
    .with_location(Some(location(&e.at)))
    .with_cause(if notes.is_empty() { e.message.clone() } else { e.to_string() })
    .with_details((!notes.is_empty()).then(|| json!({ "notes": notes })))
}

/// Classifies an arbitrary `anyhow::Error` from `stage` into a structured [`Diagnostic`].
pub fn classify_error(stage: Stage, err: &anyhow::Error) -> Diagnostic {
    if let Some(diag) = err.downcast_ref::<Diagnostic>() {
        return diag.clone();
    }
    if let Some(known) = err.downcast_ref::<KnownFailure>() {
        let stage = known.stage.unwrap_or(stage);
        return Diagnostic::new(known.category, stage, format!("{err:#}"), known.next_action.clone());
    }
    if let Some(e) = err.downcast_ref::<LangError>() {
        return program_error(stage, e);
    }
    if let Some(bf) = err.downcast_ref::<BuildFailure>() {
        return parse_bazel_rattle_failure(&bf.output, stage, &bf.target, None);
    }

    let cause = format!("{err:#}");
    let lower = cause.to_ascii_lowercase();
    let location = extract_location(&cause);

    for rule in CLASSIFY_RULES {
        if (rule.matches)(&lower, stage) {
            let resolved_stage = (rule.resolve_stage)(&lower, stage);
            let obligation = matches!(rule.category, Category::ProofFailure | Category::GuardProofFailure)
                .then(|| extract_fallback_obligation(&cause, &lower))
                .flatten();
            return Diagnostic::new(rule.category, resolved_stage, cause, rule.next_action)
                .with_location(location)
                .with_obligation(obligation);
        }
    }

    let (category, next_action) = match stage {
        Stage::Doctor | Stage::Toolchain => {
            (Category::ToolchainConfig, "Run `barchan doctor` to inspect the toolchain and follow its recovery hints.")
        }
        Stage::Config => (
            Category::ConfigError,
            "Check `CONTRACT`, `EVM.json`, and project configuration files, then re-run the command.",
        ),
        Stage::SourceProof => (Category::ProofFailure, "Inspect the Rattle proof output and re-run `barchan build`."),
        Stage::MirExport => {
            (Category::ConfigError, "Check the MIR export file path and format, or re-export it with `barchan build`.")
        }
        Stage::Validation => (
            Category::ValidationError,
            "Adjust the exported function to stay within the supported MIR subset and re-run `barchan build`.",
        ),
        Stage::GuardProof => (
            Category::GuardProofFailure,
            "Align the function's `requires` precondition with the EVM guard and re-run `barchan build`.",
        ),
        Stage::Codegen | Stage::Solc => {
            (Category::CodegenError, "Inspect the code generation or `solc` output and re-run `barchan build`.")
        }
        Stage::HostRun | Stage::EvmTest => {
            (Category::TestFailure, "Inspect the failing test checks above and re-run the command.")
        }
        Stage::Format => (
            Category::SyntaxError,
            "Fix the error at the reported location and re-run `barchan fmt`; the file is unchanged.",
        ),
        Stage::ClientTest => (Category::TestFailure, "Read the failing client tests above, then re-run the command."),
        // A claim of `verify` that fails is a diagnostic of its own.
        Stage::Debug => (
            Category::ConfigError,
            "Check the trace file, the RPC node and each `--artifact` directory, then re-run `barchan debug`.",
        ),
        Stage::Init
        | Stage::Status
        | Stage::Publication
        | Stage::Evidence
        | Stage::Verify
        | Stage::Watch
        | Stage::Editor => (Category::InternalError, "Inspect the error details above and re-run the command."),
    };

    Diagnostic::new(category, stage, cause, next_action).with_location(location)
}

/// Parses captured Bazel and Rattle output from a failed build into a structured [`Diagnostic`].
///
/// Strips `remap_prefix` (such as `gen/project/my_counter/`) from paths in locations, causes, and excerpts so
/// diagnostics refer to the author's own files.
pub fn parse_bazel_rattle_failure(output: &str, stage: Stage, target: &str, remap_prefix: Option<&str>) -> Diagnostic {
    let remapped = remap_text(output, remap_prefix);
    let location = extract_location(&remapped);
    let headline = extract_rattle_headline(&remapped);
    let goals = parse_rattle_goals(&remapped);
    let excerpt = build_excerpt(&remapped);
    let lower = remapped.to_ascii_lowercase();

    let (category, resolved_stage, default_message, next_action) =
        classify_bazel_failure(&lower, stage, target, !goals.is_empty());

    let message = headline.clone().unwrap_or(default_message);
    let obligation = if matches!(category, Category::ProofFailure | Category::GuardProofFailure) {
        if !goals.is_empty() {
            Some(goals.iter().map(Goal::summary).collect::<Vec<_>>().join("; "))
        } else {
            extract_fallback_obligation(&remapped, &lower)
        }
    } else {
        None
    };

    let cause = extract_bazel_cause(&remapped, &lower, headline.as_deref(), target);
    let mut details = serde_json::Map::new();
    details.insert("target".to_owned(), json!(target));
    if !goals.is_empty() {
        details.insert("obligations".to_owned(), Value::Array(goals.iter().map(Goal::json).collect()));
    }
    details.insert("raw_excerpt".to_owned(), json!(excerpt));

    Diagnostic::new(category, resolved_stage, message, next_action)
        .with_location(location)
        .with_obligation(obligation)
        .with_cause(cause)
        .with_details(Some(Value::Object(details)))
}

fn classify_bazel_failure(
    lower: &str,
    stage: Stage,
    target: &str,
    has_goals: bool,
) -> (Category, Stage, String, &'static str) {
    let is_mir_mismatch = contains_any(lower, MIR_MISMATCH_PATTERNS)
        || (lower.contains("no crate of") && lower.contains("holds the items of"));
    if is_mir_mismatch {
        return (
            Category::ProofFailure,
            Stage::MirExport,
            format!("exported MIR for {target} does not match the verdict-checked proof"),
            "Rebuild cleanly without substituting `.rtm` or proof files so the exported MIR matches the verdict's checked theorem.",
        );
    }

    if contains_any(lower, UNPROVED_PATTERNS) {
        return (
            Category::ProofFailure,
            stage,
            format!("{target} depends on an unproved crate or missing ProofInfo provider"),
            "Enable proofs on the crate and its dependencies (remove `proved = False` or `unproved` modules) and re-run `barchan build`.",
        );
    }

    // Rattle is compiled from source, so rustc or the linker can fail before any user file is read.
    if failed_action(lower, "compiling rust ") {
        return (
            Category::ToolchainConfig,
            stage,
            format!("Bazel could not compile the Rattle tools needed for {target}"),
            "Inspect the compiler or linker error in the excerpt, check that no other toolchain's `ld.lld` or `clang` precedes the system tools on `PATH`, run `barchan doctor`, then re-run `barchan build`.",
        );
    }

    let has_tactic_goals = has_goals || lower.contains("has goals that its tactic doesn't prove");
    if !has_tactic_goals
        && (failed_action(lower, "checking the contracts of ")
            || failed_action(lower, "running the mir step of ")
            || has_rattle_syntax_error(lower))
    {
        return (
            Category::SyntaxError,
            stage,
            format!("Rattle failed to parse or type-check {target}"),
            "Fix the syntax or type error at the reported source location and re-run `barchan build`.",
        );
    }

    if contains_any(
        lower,
        &[
            "has no function ",
            "is a declaration without a body",
            "has no items",
            "missing input file",
            "no such target",
        ],
    ) {
        return (
            Category::ConfigError,
            Stage::Config,
            format!("crate configuration or target error for {target}"),
            "Check `barchan.json` (`functions`), `BUILD.bazel`, and `src/lib.rt`, then re-run `barchan build`.",
        );
    }

    if stage == Stage::GuardProof || lower.contains("_evm_guard") {
        return (
            Category::GuardProofFailure,
            Stage::GuardProof,
            format!("EVM guard proof failed for {target}"),
            "The EVM guard admits inputs outside the function's `requires` precondition; relax `requires` or add an EVM-visible check, then re-run `barchan build`.",
        );
    }

    if stage == Stage::HostRun {
        return (
            Category::TestFailure,
            Stage::HostRun,
            format!("Rattle host interpreter run failed for {target}"),
            "Inspect the host interpreter output for the failing input and re-run `barchan test`.",
        );
    }

    if has_goals
        || failed_action(lower, "theorem of ")
        || failed_action(lower, "checking the verdict over ")
        || contains_any(lower, &["failed to prove", "has goals that its tactic doesn't prove", "unsolved"])
    {
        return (
            Category::ProofFailure,
            stage,
            format!("Rattle source proof failed for {target}"),
            "Inspect the failing proof goals and counterexamples, align the function body, `requires`/`ensures`, or `proofs/` file, and re-run `barchan build`.",
        );
    }

    (
        Category::InternalError,
        stage,
        format!("Bazel build failed for {target}"),
        "Inspect the Bazel output in details and re-run `barchan build`.",
    )
}

/// One Rattle proof goal, parsed from `goal <name>, line <L> : <statement>` and the comments under it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Goal {
    pub(crate) name: String,
    /// Where the function that owns the goal starts, from the `-->` line above its goals.
    pub(crate) owner: Option<Location>,
    pub(crate) line: Option<usize>,
    pub(crate) statement: String,
    /// The terms Rattle's tactic assigned to refute the goal, without their `known.` prefix, and their values.
    pub(crate) values: Vec<(String, Option<String>)>,
    comments: String,
}

impl Goal {
    pub(crate) fn counterexample(&self) -> Option<String> {
        if self.values.is_empty() {
            return None;
        }
        let shown: Vec<String> = self
            .values
            .iter()
            .map(|(name, value)| match value {
                Some(value) => format!("`known.{name}` = `{value}`"),
                None => format!("`known.{name}`"),
            })
            .collect();
        Some(format!("at {}", shown.join(", ")))
    }

    fn summary(&self) -> String {
        let statement = self.statement.replace('\n', " ");
        let mut s = match self.line {
            Some(line) => format!("goal {}, line {line} : {statement}", self.name),
            None => format!("goal {} : {statement}", self.name),
        };
        if let Some(ce) = self.counterexample() {
            let _ = write!(s, " ({ce})");
        }
        s
    }

    pub(crate) fn json(&self) -> Value {
        json!({
            "name": self.name,
            "line": self.line,
            "statement": self.statement,
            "counterexample": self.counterexample(),
            // Rattle's solver found the values. `blame` says whether the code gets to the failure on them.
            "counterexample_confirmed": false,
        })
    }
}

pub(crate) fn parse_rattle_goals(text: &str) -> Vec<Goal> {
    let mut goals: Vec<Goal> = Vec::new();
    let mut owner = None;
    // A clause with a line comment or a long proposition spans lines, up to its closing bracket.
    let mut open = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if open && let Some(current) = goals.last_mut() {
            current.statement.push('\n');
            current.statement.push_str(trimmed);
            open = !trimmed.contains('⟧');
        } else if let Some(pointer) = trimmed.strip_prefix("--> ") {
            owner = parse_colon_location(pointer, true);
        } else if let Some(mut goal) = parse_goal_header(trimmed) {
            goal.owner = owner.clone();
            open = goal.statement.contains('⟦') && !goal.statement.contains('⟧');
            goals.push(goal);
        } else if let Some(comment) = trimmed.strip_prefix("--")
            && let Some(current) = goals.last_mut()
        {
            current.comments.push_str(comment);
        }
    }
    for goal in &mut goals {
        goal.values = refuting_values(&goal.comments);
    }
    goals
}

fn parse_goal_header(trimmed: &str) -> Option<Goal> {
    let rest = trimmed.strip_prefix("goal ")?;
    let (head, statement) = rest.split_once(" : ").or_else(|| rest.split_once(':'))?;
    let statement = statement.trim();
    if statement.is_empty() {
        return None;
    }
    let (name, line) = if let Some((name, line_str)) = head.split_once(", line ") {
        (name.trim(), line_str.trim().parse::<usize>().ok())
    } else {
        (head.trim(), None)
    };
    if name.is_empty() {
        return None;
    }
    Some(Goal {
        name: name.to_owned(),
        owner: None,
        line,
        statement: statement.to_owned(),
        values: Vec::new(),
        comments: String::new(),
    })
}

/// Reads the ``at `known.args.x` = `0`, ...`` list at the end of a goal's comments, which wraps anywhere between
/// its terms. Compound terms such as a product of two arguments follow from the named ones and are left out.
fn refuting_values(comments: &str) -> Vec<(String, Option<String>)> {
    let Some((_, list)) = comments.split_once(" at `") else { return Vec::new() };
    // Every second piece is quoted: `name`, separator, value or the next name, separator, ...
    let pieces: Vec<&str> = list.split('`').collect();
    let mut values = Vec::new();
    let mut at = 0;
    while let Some(term) = pieces.get(at) {
        let value = match pieces.get(at + 1) {
            Some(separator) if separator.trim() == "=" => pieces.get(at + 2).map(|v| (*v).to_owned()),
            _ => None,
        };
        at += if value.is_some() { 4 } else { 2 };
        if let Some(name) = term.strip_prefix("known.")
            && !name.contains(char::is_whitespace)
        {
            values.push((name.to_owned(), value));
        }
    }
    values
}

fn extract_rattle_headline(text: &str) -> Option<String> {
    for line in text.lines() {
        let trimmed = line.trim();
        for prefix in ["error: ", "Error in fail: "] {
            if let Some(rest) = trimmed.strip_prefix(prefix) {
                let msg = rest.trim();
                if !msg.is_empty() {
                    return Some(msg.to_owned());
                }
            }
        }
    }
    None
}

fn extract_fallback_obligation(text: &str, lower: &str) -> Option<String> {
    let mut specific = Vec::new();
    let mut theorem = None;
    for (line, lower_line) in text.lines().zip(lower.lines()) {
        let trimmed = line.trim();
        if trimmed.is_empty() || is_bazel_noise(trimmed) {
            continue;
        }
        let cleaned = strip_gutter(trimmed);
        let lower_cleaned = strip_gutter(lower_line.trim());
        if contains_any(
            lower_cleaned,
            &[
                "ensures",
                "requires",
                "postcondition",
                "precondition",
                "failed to prove",
                "could not prove",
                "cannot prove",
                "unsolved",
                "admitted_",
            ],
        ) {
            if !specific.iter().any(|existing| existing == cleaned) {
                specific.push(cleaned.to_owned());
                if specific.len() == 2 {
                    break;
                }
            }
        } else if theorem.is_none()
            && let Some(idx) = lower_cleaned.find("theorem of ")
        {
            let slice = cleaned[idx..].trim();
            let slice = slice.split(" failed").next().unwrap_or(slice).trim();
            theorem = Some(slice.to_owned());
        }
    }
    if !specific.is_empty() { Some(specific.join("; ")) } else { theorem }
}

fn strip_gutter(trimmed: &str) -> &str {
    if let Some((left, right)) = trimmed.split_once('|')
        && (left.trim().is_empty() || left.trim().chars().all(|c| c.is_ascii_digit()))
    {
        return right.trim();
    }
    trimmed
}

fn extract_bazel_cause(text: &str, lower: &str, headline: Option<&str>, target: &str) -> String {
    let mut lines = Vec::new();
    for (line, lower_line) in text.lines().zip(lower.lines()) {
        let trimmed = line.trim();
        if trimmed.is_empty() || is_bazel_noise(trimmed) {
            continue;
        }
        let lower_trimmed = lower_line.trim();
        let interesting = starts_with_any(trimmed, &["ERROR:", "Error in fail:", "error:"])
            || contains_any(
                lower_trimmed,
                &[
                    "theorem of ",
                    "differs from the mir",
                    "isn't a file of mir",
                    "doesn't cover the theorem",
                    "mandatory providers",
                    "which isn't proved",
                    "the host harness ended with",
                ],
            );
        // Bazel's own summary adds nothing, and its command line belongs in the excerpt.
        let interesting = interesting && trimmed != "ERROR: Build did NOT complete successfully";
        let trimmed = trimmed.split(": error executing ").next().unwrap_or(trimmed);
        if interesting && !lines.iter().any(|existing| existing == trimmed) {
            lines.push(trimmed.to_owned());
            if lines.len() >= 12 {
                break;
            }
        }
    }
    if !lines.is_empty() {
        return lines.join("\n");
    }
    if let Some(h) = headline {
        return h.to_owned();
    }
    text.lines()
        .map(str::trim)
        .rev()
        .find(|l| !l.is_empty() && !is_bazel_noise(l))
        .map(str::to_owned)
        .unwrap_or_else(|| format!("bazel build {target} failed"))
}

fn build_excerpt(text: &str) -> String {
    let mut relevant: Vec<&str> = text
        .lines()
        .rev()
        .filter(|l| {
            let trimmed = l.trim();
            !trimmed.is_empty() && !is_bazel_noise(trimmed)
        })
        .take(MAX_EXCERPT_LINES)
        .collect();
    relevant.reverse();
    relevant.join("\n")
}

fn is_bazel_noise(trimmed: &str) -> bool {
    // A progress line such as `[459 / 466] Checking the theorem of //...`.
    let is_progress = trimmed
        .strip_prefix('[')
        .and_then(|rest| rest.split_once(']'))
        .and_then(|(counts, _)| counts.split_once(" / "))
        .is_some_and(|(done, _)| done.replace(',', "").parse::<u64>().is_ok());
    is_progress
        || starts_with_any(
            trimmed,
            &[
                "Loading:",
                "Analyzing:",
                "INFO:",
                "DEBUG:",
                "Computing main repo mapping:",
                "Use --verbose_failures",
                "Elapsed time:",
            ],
        )
}

pub(crate) fn remap_text<'a>(text: &'a str, prefix: Option<&str>) -> Cow<'a, str> {
    let Some(p) = prefix.map(|p| p.trim_end_matches('/')).filter(|p| !p.is_empty()) else {
        return Cow::Borrowed(text);
    };
    if !text.contains(p) {
        return Cow::Borrowed(text);
    }
    let slash = format!("{p}/");
    if text.contains(&slash) { Cow::Owned(text.replace(&slash, "")) } else { Cow::Borrowed(text) }
}

/// Whether Bazel reported that the action described by `step` failed. Its progress lines name the same step while
/// it runs, whether or not it passes.
fn failed_action(lower: &str, step: &str) -> bool {
    lower.lines().any(|line| line.starts_with("error: ") && line.contains(step) && line.contains(" failed: "))
}

fn has_rattle_syntax_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "syntax error",
            "parse error",
            "unexpected token",
            "expected an expression",
            "expected a ",
            "expected `",
            "unterminated",
            "type error",
            "type mismatch",
            "mismatched types",
            "unknown identifier",
            "cannot find ",
            "not found in this scope",
            "not in scope",
            "unresolved",
        ],
    )
}

fn parse_spaced_location(line: &str) -> Option<Location> {
    let mut search_from = 0;
    while let Some(rel) = line[search_from..].find(": ") {
        let idx = search_from + rel;
        let before = &line[..idx];
        let after = &line[idx + 2..];
        if let Some(raw_file) = before.split_whitespace().last() {
            let file = trim_token_delimiters(raw_file);
            if is_valid_file_path(file)
                && let Some((line_no, col_no)) = parse_leading_line_col(after)
            {
                return Some(Location { file: file.to_owned(), line: Some(line_no), column: Some(col_no) });
            }
        }
        search_from = idx + 2;
    }
    None
}

fn parse_leading_line_col(s: &str) -> Option<(usize, usize)> {
    let token = s.split_whitespace().next()?;
    let body = token.strip_suffix(':')?;
    let (l, c) = body.split_once(':')?;
    let line = l.parse::<usize>().ok().filter(|&n| n > 0)?;
    let col = c.parse::<usize>().ok().filter(|&n| n > 0)?;
    Some((line, col))
}

fn parse_colon_location(body: &str, allow_two_part: bool) -> Option<Location> {
    let (head, last) = body.rsplit_once(':')?;
    let last_num = last.parse::<usize>().ok().filter(|&n| n > 0)?;
    if let Some((file, line_str)) = head.rsplit_once(':')
        && let Ok(line_num) = line_str.parse::<usize>()
        && line_num > 0
        && is_valid_file_path(file)
    {
        return Some(Location { file: file.to_owned(), line: Some(line_num), column: Some(last_num) });
    }
    if (allow_two_part || !head.contains(':')) && is_valid_file_path(head) {
        return Some(Location { file: head.to_owned(), line: Some(last_num), column: None });
    }
    None
}

fn trim_token_delimiters(token: &str) -> &str {
    token.trim_matches(|c: char| matches!(c, '(' | ')' | '[' | ']' | ',' | '\'' | '"' | '`'))
}

fn is_valid_file_path(s: &str) -> bool {
    if s.is_empty()
        || s.starts_with("//")
        || s.starts_with('@')
        || s.contains("://")
        || s.chars()
            .any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';'))
    {
        return false;
    }
    // Reject bare numbers or IPv4 addresses such as `127.0.0.1`.
    if s.chars().all(|c| c.is_ascii_digit() || c == '.') {
        return false;
    }
    let has_alpha = s.chars().any(|c| c.is_ascii_alphabetic());
    if !has_alpha {
        return false;
    }
    // Require a path separator, a file extension, or an uppercase project file such as `CONTRACT`.
    s.contains('/') || s.contains('.') || (s.len() >= 2 && s.chars().all(|c| c.is_ascii_uppercase() || c == '_'))
}

fn contains_any(haystack: &str, needles: &[&str]) -> bool {
    needles.iter().any(|needle| haystack.contains(needle))
}

fn starts_with_any(haystack: &str, prefixes: &[&str]) -> bool {
    prefixes.iter().any(|prefix| haystack.starts_with(prefix))
}

fn toolchain_stage(stage: Stage) -> Stage {
    match stage {
        Stage::Doctor => Stage::Doctor,
        _ => Stage::Toolchain,
    }
}

fn is_missing_tool(lower: &str, stage: Stage) -> bool {
    contains_any(lower, &["could not run ", "command not found", "not found in path", "failed to spawn"])
        || (lower.contains("no such file or directory") && matches!(stage, Stage::Toolchain | Stage::Doctor))
}

fn is_mismatched_tool(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "requires solc",
            "is not anvil",
            "is not forge",
            "reports `",
            "compiler_hash",
            "pins compiler",
            "another version of the compiler",
        ],
    ) || (lower.contains("it is at ")
        && (lower.contains("git submodule update") || lower.contains("setup-toolchain.sh --install")))
}

fn is_toolchain_config(lower: &str, stage: Stage) -> bool {
    contains_any(
        lower,
        &[
            "not checked out",
            "not installed",
            "missing or invalid revision stamp",
            "not bootstrapped",
            "setup.bazelrc",
            "toolchain checks failed",
            "not inside a bazel module",
            "not a compiler pin",
        ],
    ) || matches!(stage, Stage::Doctor | Stage::Toolchain)
}

fn is_init_conflict(lower: &str, stage: Stage) -> bool {
    contains_any(lower, &["refusing to overwrite", "init conflict"])
        || (stage == Stage::Init
            && contains_any(lower, &["already exists", "exists and is not a directory", "conflict", "not empty"]))
}

fn is_guard_proof_failure(lower: &str, stage: Stage) -> bool {
    stage == Stage::GuardProof || lower.contains("_evm_guard")
}

fn is_source_proof_failure(lower: &str) -> bool {
    contains_any(lower, MIR_MISMATCH_PATTERNS)
        || contains_any(lower, UNPROVED_PATTERNS)
        || contains_any(
            lower,
            &["theorem of ", "failed to prove", "has goals that its tactic doesn't prove", "unsolved"],
        )
}

fn is_solc_or_codegen_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "solc rejected",
            "solc exited",
            "solc produced no",
            "solc printed invalid json",
            "solc's ",
            "must define exactly one contract",
        ],
    )
}

fn is_config_syntax_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "not valid json",
            "is not json",
            "expected value at line",
            "eof while parsing",
            "key must be a string",
            "trailing characters",
            "not utf-8",
            "unexpected character",
            "unexpected token",
            "syntax error",
            "parse error",
            "is not a decimal or a 0x literal",
            "expected a declaration",
            "expected a type",
            "expected a root slot",
            "expected a value",
            "expected `==` or `!=`",
            "expected an expression",
            "a read binds one name",
            "a read must bind a name",
            "must bind its results",
            "is a keyword, not",
            "is a type name, not",
        ],
    ) || (lower.contains("expected `") && !lower.contains("expected 40 hex digits"))
}

fn is_validation_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "is unsupported",
            "are unsupported",
            "only strict ",
            "returns a constant",
            "is not declared",
            "is assigned twice",
            "before it is assigned",
            "assigns to parameter",
            "mixed widths",
            "compares two constants",
            "has no body",
            "does not end in a return",
            "branch's test",
            "only one branch",
            "word-profile",
            "exactly one parameter of type",
            "only the parameter's type",
        ],
    )
}

fn is_config_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "duplicate name",
            "unknown extern",
            "unknown item",
            "unknown storage",
            "unknown event",
            "is not exported",
            "does not fit the export",
            "unsupported slot",
            "repeats the name or root",
            "the zero address",
            "expected 40 hex digits",
            "divmod results must be checked",
            "discards what extern",
            "field `",
            "field '",
            "must take one u8",
            "found a bool",
            "is not a rattle library crate",
            "source directories must be real directories",
        ],
    ) || (lower.contains("contract:") && contains_any(lower, &["expected ", "extern "]))
}

fn is_test_failure(lower: &str, stage: Stage) -> bool {
    contains_any(
        lower,
        &[
            "evm checks failed",
            "the host harness ended with",
            "harness line ",
            "anvil exited",
            "anvil did not",
            "deployment failed:",
        ],
    ) || (matches!(stage, Stage::HostRun | Stage::EvmTest) && lower.contains("anvil"))
}

fn is_usage_error(lower: &str) -> bool {
    contains_any(
        lower,
        &[
            "--record applies only",
            "applies only to",
            "is given twice",
            "--set takes",
            "pass `--name`",
            "pass `--name <name>`",
        ],
    )
}

#[cfg(test)]
mod tests {
    use anyhow::anyhow;
    use serde_json::json;

    use super::*;

    #[test]
    fn category_strings_and_exit_codes_match_contract() {
        let cases = [
            (Category::Usage, "usage", 2),
            (Category::MissingTool, "missing_tool", 3),
            (Category::MismatchedTool, "mismatched_tool", 3),
            (Category::ToolchainConfig, "toolchain_config", 3),
            (Category::SyntaxError, "syntax_error", 4),
            (Category::ProgramError, "program_error", 4),
            (Category::ConfigError, "config_error", 4),
            (Category::ProofFailure, "proof_failure", 5),
            (Category::GuardProofFailure, "guard_proof_failure", 5),
            (Category::ValidationError, "validation_error", 6),
            (Category::CodegenError, "codegen_error", 7),
            (Category::TestFailure, "test_failure", 8),
            (Category::InitConflict, "init_conflict", 9),
            (Category::ArtifactConflict, "artifact_conflict", 10),
            (Category::Unformatted, "unformatted", 4),
            (Category::StaleSourceMap, "stale_source_map", 11),
            (Category::StaleArtifacts, "stale_artifacts", 11),
            (Category::LockMismatch, "lock_mismatch", 12),
            (Category::InternalError, "internal_error", 1),
        ];
        assert_eq!(cases.map(|(cat, _, _)| cat), Category::ALL);
        for (cat, expected_name, expected_code) in cases {
            assert_eq!(cat.as_str(), expected_name, "category name for {cat:?}");
            assert_eq!(cat.exit_code(), expected_code, "exit code for {cat:?}");
        }
    }

    #[test]
    fn stage_strings_are_snake_case() {
        let cases = [
            (Stage::Init, "init"),
            (Stage::Doctor, "doctor"),
            (Stage::Status, "status"),
            (Stage::Toolchain, "toolchain"),
            (Stage::Config, "config"),
            (Stage::SourceProof, "source_proof"),
            (Stage::MirExport, "mir_export"),
            (Stage::Validation, "validation"),
            (Stage::GuardProof, "guard_proof"),
            (Stage::Codegen, "codegen"),
            (Stage::Solc, "solc"),
            (Stage::Publication, "publication"),
            (Stage::HostRun, "host_run"),
            (Stage::EvmTest, "evm_test"),
            (Stage::ClientTest, "client_test"),
            (Stage::Evidence, "evidence"),
            (Stage::Verify, "verify"),
            (Stage::Watch, "watch"),
            (Stage::Format, "format"),
            (Stage::Editor, "editor"),
            (Stage::Debug, "debug"),
        ];
        assert_eq!(cases.map(|(stage, _)| stage), Stage::ALL);
        for (stage, expected) in cases {
            assert_eq!(stage.as_str(), expected);
        }
    }

    #[test]
    fn extract_location_parses_supported_forms_and_ignores_non_locations() {
        assert_eq!(
            extract_location("CONTRACT: 7:9: duplicate name `covers`"),
            Some(Location { file: "CONTRACT".into(), line: Some(7), column: Some(9) })
        );
        assert_eq!(
            extract_location("in scratch/wm_limbs: wm_limbs/CONTRACT: 7:9: expected uint256"),
            Some(Location { file: "wm_limbs/CONTRACT".into(), line: Some(7), column: Some(9) })
        );
        assert_eq!(
            extract_location("error: bad expr\n  --> src/lib.rt:6:15\n   |\n 6 | }"),
            Some(Location { file: "src/lib.rt".into(), line: Some(6), column: Some(15) })
        );
        assert_eq!(
            extract_location("src/lib.rt:4:1: unexpected token"),
            Some(Location { file: "src/lib.rt".into(), line: Some(4), column: Some(1) })
        );
        assert_eq!(
            extract_location("src/lib.rt:12: parse error"),
            Some(Location { file: "src/lib.rt".into(), line: Some(12), column: None })
        );
        assert_eq!(extract_location("failed to connect to http://127.0.0.1:8545"), None);
        assert_eq!(extract_location("bazel build //examples/counter:evm failed"), None);
        assert_eq!(extract_location("bazel build //examples/counter:123: failed"), None);
        assert_eq!(extract_location("rpc server at 127.0.0.1:8545: timeout"), None);
    }

    #[test]
    fn a_known_failure_keeps_its_category_at_every_stage_and_in_every_context() {
        for stage in Stage::ALL {
            let inner = anyhow!("could not run solc: failed to prove `x`");
            let e = inner.context(KnownFailure::conflict("out/a changed", "Build again.")).context("in out");
            let d = classify_error(stage, &e);
            assert_eq!((d.category, d.stage), (Category::ArtifactConflict, stage));
            assert_eq!(d.message, "in out: out/a changed: could not run solc: failed to prove `x`");
            assert_eq!(d.next_action, "Build again.");
            let e = anyhow!(KnownFailure::conflict("out/a exists", "Delete it.").at(Stage::Publication));
            assert_eq!(classify_error(stage, &e).stage, Stage::Publication);
        }
    }

    #[test]
    fn an_unreadable_source_tree_is_a_config_error() {
        let symlinked = anyhow!("specs is a symlink; source directories must be real directories");
        for stage in [Stage::Config, Stage::Status, Stage::Evidence] {
            assert_eq!(classify_error(stage, &symlinked).category, Category::ConfigError);
        }
    }

    #[test]
    fn parse_bazel_rattle_failure_handles_live_syntax_error_and_remaps_prefix() {
        let output = "\
Loading: 0 packages loaded
Analyzing: target //gen/project/my_counter:evm (1 packages loaded)
ERROR: /work/rattle/gen/project/my_counter/BUILD.bazel:5:15: Running the mir step of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed
error: expected an expression
 --> gen/project/my_counter/src/lib.rt:7:1
  |
7 | }
  | ^
INFO: Elapsed time: 1.2s
";
        let diag = parse_bazel_rattle_failure(
            output,
            Stage::SourceProof,
            "//gen/project/my_counter:evm",
            Some("gen/project/my_counter/"),
        );
        assert_eq!(diag.category, Category::SyntaxError);
        assert_eq!(diag.stage, Stage::SourceProof);
        assert_eq!(diag.message, "expected an expression");
        assert_eq!(diag.location, Some(Location { file: "src/lib.rt".into(), line: Some(7), column: Some(1) }));
        assert_eq!(diag.obligation, None);
        let excerpt = diag.details.as_ref().unwrap()["raw_excerpt"].as_str().unwrap();
        assert!(excerpt.contains("--> src/lib.rt:7:1"));
        assert!(!excerpt.contains("Loading:"));
        assert!(!excerpt.contains("INFO:"));
        assert!(!excerpt.contains("gen/project/my_counter/src/lib.rt"));
    }

    #[test]
    fn parse_bazel_rattle_failure_classifies_contract_clause_scope_error_as_syntax_error() {
        let output = "\
ERROR: /work/rattle/gen/project/new_counter/BUILD.bazel:5:15: Checking the contracts of //gen/project/new_counter:new_counter failed: (Exit 1): rattle failed
error: `<=` is not in scope
 --> gen/project/new_counter/src/lib.rt:3:18
  |
3 |     requires { x <= 254 }
  |                  ^^
";
        let diag = parse_bazel_rattle_failure(
            output,
            Stage::SourceProof,
            "//gen/project/new_counter:evm",
            Some("gen/project/new_counter/"),
        );
        assert_eq!(diag.category, Category::SyntaxError);
        assert_eq!(diag.category.exit_code(), 4);
        assert_eq!(diag.stage, Stage::SourceProof);
        assert_eq!(diag.message, "`<=` is not in scope");
        assert_eq!(diag.location, Some(Location { file: "src/lib.rt".into(), line: Some(3), column: Some(18) }));
        assert_eq!(diag.obligation, None);

        // Any other error of that step is the author's syntax or typing too, not an internal one.
        let mistyped = output.replace("`<=` is not in scope", "expected a proposition");
        let diag = parse_bazel_rattle_failure(&mistyped, Stage::SourceProof, "//gen/project/new_counter:evm", None);
        assert_eq!(diag.category, Category::SyntaxError);

        // Bazel's progress lines name steps that passed, so they must not decide the category.
        let progress = "\
[1 / 3] Checking the contracts of //gen/project/new_counter:new_counter; 1s linux-sandbox
[2 / 3] Running the mir step of //gen/project/new_counter:new_counter; 1s linux-sandbox
ERROR: /work/rattle/gen/project/new_counter/BUILD.bazel:5:15: Checking the theorem of //gen/project/new_counter:new_counter failed: (Exit 1): rattle failed
error: failed to prove `increment`
";
        let diag = parse_bazel_rattle_failure(progress, Stage::SourceProof, "//gen/project/new_counter:evm", None);
        assert_eq!(diag.category, Category::ProofFailure);
    }

    #[test]
    fn parse_bazel_rattle_failure_extracts_live_source_proof_goals_and_counterexamples() {
        let output = "\
ERROR: /work/rattle/gen/project/my_counter/BUILD.bazel:5:15: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed
error: `increment` has goals that its tactic doesn't prove
 --> gen/project/my_counter/src/lib.rt:2:1
  |
2 | pub fn increment(x: u8) -> u8
  | ^
    goal overflow_add-result, line 6 : (args.x + 2) < (2 ^ 8)
      -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
      -- The hypotheses hold, and the goal fails, where it asks for `...`, at `known.args.x` = `254`
    goal returns, line 6 : ⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2
      -- change the statement, or bring in a hypothesis that rules out the values shown — `grind_qf`: the goal does not follow.
      -- The hypotheses hold, and the goal fails, where it asks for `...`
      -- at `known.args.x` = `0`
";
        let diag = parse_bazel_rattle_failure(
            output,
            Stage::SourceProof,
            "//gen/project/my_counter:evm",
            Some("gen/project/my_counter"),
        );
        assert_eq!(diag.category, Category::ProofFailure);
        assert_eq!(diag.stage, Stage::SourceProof);
        assert_eq!(diag.location, Some(Location { file: "src/lib.rt".into(), line: Some(2), column: Some(1) }));
        let ob = diag.obligation.as_deref().expect("obligation should be populated");
        assert!(ob.contains("goal overflow_add-result, line 6 : (args.x + 2) < (2 ^ 8)"));
        assert!(ob.contains("goal returns, line 6 : ⟦result ≡ x + 1⟧"));
        assert!(ob.contains("at `known.args.x` = `254`"));
        assert!(ob.contains("at `known.args.x` = `0`"));

        let details = diag.details.as_ref().unwrap();
        let obligations = details["obligations"].as_array().expect("structured obligations array");
        assert_eq!(obligations.len(), 2);
        assert_eq!(obligations[0]["name"], "overflow_add-result");
        assert_eq!(obligations[0]["line"], 6);
        assert_eq!(obligations[0]["counterexample"], "at `known.args.x` = `254`");
        assert_eq!(obligations[1]["name"], "returns");
        assert_eq!(obligations[1]["counterexample"], "at `known.args.x` = `0`");

        let rendered = format_human_error(&diag, None);
        assert!(rendered.contains("Checking the theorem of //gen/project/my_counter:my_counter failed"));
        assert!(rendered.contains("error[proof_failure] (stage: source_proof):"));
        assert!(rendered.contains("at: src/lib.rt:2:1"));
        assert!(rendered.contains("obligation:"));
    }

    #[test]
    fn parse_bazel_rattle_failure_handles_guard_proof_and_mir_substitution() {
        let guard_output = "\
ERROR: /work/rattle/gen/narrow_pre_evm_guard/BUILD.bazel:5:15: Checking the theorem of //gen/narrow_pre_evm_guard:narrow_pre_evm_guard failed: (Exit 1): rattle failed
error: `admitted_increment` has goals that its tactic doesn't prove
 --> gen/narrow_pre_evm_guard/src/lib.rt:6:1
  |
6 | pub fn admitted_increment(x: u8) -> u8
  | ^
    goal increment-requires, line 10 : ⟦x < 100⟧ where x = args.x
      -- ... at `known.args.x` = `100`
";
        let guard_diag =
            parse_bazel_rattle_failure(guard_output, Stage::GuardProof, "//gen/narrow_pre_evm_guard:proved", None);
        assert_eq!(guard_diag.category, Category::GuardProofFailure);
        assert_eq!(guard_diag.stage, Stage::GuardProof);
        assert!(guard_diag.cause.contains("theorem of //gen/narrow_pre_evm_guard"));
        assert!(guard_diag.obligation.as_deref().unwrap().contains("goal increment-requires, line 10"));

        let subst_output = "\
ERROR: /work/rattle/scratch/subst_mir/BUILD.bazel:5:1: Exporting //scratch/subst_mir:counter for the EVM failed: (Exit 1)
error: counter::increment in bazel-out/k8-fastbuild/bin/scratch/subst_mir/counter.rtm differs from the MIR that the verdict checked
";
        let subst_diag = parse_bazel_rattle_failure(subst_output, Stage::SourceProof, "//scratch/subst_mir:evm", None);
        assert_eq!(subst_diag.category, Category::ProofFailure);
        assert_eq!(subst_diag.stage, Stage::MirExport);
        assert!(subst_diag.cause.contains("differs from the MIR that the verdict checked"));
    }

    #[test]
    fn classify_error_maps_each_failure_family_and_preserves_downcast() {
        let missing = classify_error(Stage::Solc, &anyhow!("could not run /no/solc: No such file or directory"));
        assert_eq!(missing.category, Category::MissingTool);
        assert_eq!(missing.category.exit_code(), 3);

        let mismatched = classify_error(
            Stage::Solc,
            &anyhow!("/tmp/solc-old is solc 0.8.29; this build requires solc 0.8.30+commit.73712a01"),
        );
        assert_eq!(mismatched.category, Category::MismatchedTool);

        let config_syntax = classify_error(
            Stage::Config,
            &anyhow!("in scratch/bad: CONTRACT: 3:5: expected a declaration, found `}}`"),
        );
        assert_eq!(config_syntax.category, Category::SyntaxError);
        assert_eq!(config_syntax.location, Some(Location { file: "CONTRACT".into(), line: Some(3), column: Some(5) }));

        let validation = classify_error(
            Stage::Validation,
            &anyhow!("wraps::increment: op 0: wrapping add is unsupported; only strict add is"),
        );
        assert_eq!(validation.category, Category::ValidationError);

        let test_fail = classify_error(Stage::EvmTest, &anyhow!("3 EVM checks failed"));
        assert_eq!(test_fail.category, Category::TestFailure);
        assert_eq!(test_fail.category.exit_code(), 8);

        let prebuilt = Diagnostic {
            category: Category::InitConflict,
            stage: Stage::Init,
            message: "refusing to overwrite src/lib.rt".into(),
            location: None,
            related: vec![],
            obligation: None,
            cause: "refusing to overwrite src/lib.rt".into(),
            next_action: "Choose an empty directory.".into(),
            details: None,
        };
        let err: anyhow::Error = prebuilt.clone().into();
        assert_eq!(classify_error(Stage::Watch, &err), prebuilt);
    }

    #[test]
    fn report_and_watch_event_json_include_verification_layer_and_artifacts() {
        let artifacts = ArtifactReport {
            status: "stale",
            dir: Some("out/my_counter".into()),
            proof_status: Some("proved".into()),
            changed_inputs: vec!["src/lib.rt".into()],
            preserved: true,
            unproved: None,
            outdated: None,
        };
        let human = artifacts.human_line().expect("stale preserved artifacts have a human line");
        assert!(human.contains("stale"));
        assert!(human.contains("preserved"));
        assert!(human.contains("src/lib.rt"));

        let absent = ArtifactReport {
            status: "absent",
            dir: None,
            proof_status: None,
            changed_inputs: vec![],
            preserved: false,
            unproved: None,
            outdated: None,
        };
        assert_eq!(absent.human_line(), None);

        let report = Report {
            command: "build".into(),
            ok: true,
            exit_code: 0,
            verification_layer: VerificationLayer::checked_build(),
            tools: ToolVersions {
                barchan: "0.1.0",
                rattle_revision: "3237c1496bb7566637d2bacf51c67d8c984d4e56",
                solc: "0.8.30+commit.73712a01",
                anvil: "1.5.1",
                bazel: "8.2.1".into(),
            },
            artifacts: Some(artifacts),
            result: Some(json!({ "dir": "out/my_counter" })),
            diagnostic: None,
        };

        let val = report.json();
        assert_eq!(val["schema"], SCHEMA);
        assert_eq!(val["ok"], true);
        assert_eq!(val["exit_code"], 0);
        assert_eq!(val["verification_layer"]["checked_build"], true);
        assert_eq!(val["verification_layer"]["unchecked_translation"], false);
        assert_eq!(val["verification_layer"]["lean_proof"], "none");
        assert_eq!(val["verification_layer"]["lean_note"], LEAN_NOTE);
        assert!(LEAN_NOTE.contains("barchan verify"));
        assert!(LEAN_NOTE.contains("verification/check.sh"));
        assert!(LEAN_NOTE.contains("automatic default-profile single-contract families"));
        assert_eq!(val["artifacts"]["status"], "stale");
        assert_eq!(val["artifacts"]["preserved"], true);
        assert_eq!(val["artifacts"]["changed_inputs"], json!(["src/lib.rt"]));

        let watch = report.watch_event_json(3, "deadbeef", 412);
        assert_eq!(watch["schema"], WATCH_EVENT_SCHEMA);
        assert_eq!(watch["sequence"], 3);
        assert_eq!(watch["input_digest"], "deadbeef");
        assert_eq!(watch["elapsed_ms"], 412);
        assert_eq!(watch["verification_layer"]["checked_build"], true);
        assert_eq!(watch["artifacts"]["status"], "stale");
    }

    #[test]
    fn format_human_error_omits_duplicate_cause_and_shows_stale_artifacts() {
        let diag = Diagnostic {
            category: Category::ProofFailure,
            stage: Stage::SourceProof,
            message: "proof failed".into(),
            location: Some(Location { file: "src/lib.rt".into(), line: Some(4), column: Some(5) }),
            related: vec![],
            obligation: Some("goal returns, line 6 : ⟦result ≡ x + 1⟧".into()),
            cause: "proof failed".into(),
            next_action: "Update the implementation or ensures clause.".into(),
            details: None,
        };
        let stale = ArtifactReport {
            status: "stale",
            dir: Some("out/counter".into()),
            proof_status: Some("proved".into()),
            changed_inputs: vec!["src/lib.rt".into()],
            preserved: true,
            unproved: None,
            outdated: None,
        };
        let rendered = format_human_error(&diag, Some(&stale));
        assert!(rendered.contains("error[proof_failure] (stage: source_proof): proof failed"));
        assert!(rendered.contains("at: src/lib.rt:4:5"));
        assert!(rendered.contains("obligation: goal returns, line 6 : ⟦result ≡ x + 1⟧"));
        assert!(!rendered.contains("cause:"));
        assert!(rendered.contains("artifacts: previous build at out/counter preserved (stale)"));
        assert!(rendered.contains("next: Update the implementation or ensures clause."));
    }

    #[test]
    fn classify_error_handles_build_failure_and_additional_toolchain_errors() {
        let bf = BuildFailure {
            target: "//scratch/unproved:evm".into(),
            status: "exit status: 1".into(),
            output: "ERROR: BUILD.bazel:10:19: in crate attribute of _barchan_export rule //scratch/unproved:evm: '//scratch/unproved:unproved' does not have mandatory providers: 'ProofInfo'".into(),
        };
        let err: anyhow::Error = bf.into();
        let diag = classify_error(Stage::SourceProof, &err);
        assert_eq!(diag.category, Category::ProofFailure);
        assert!(diag.cause.contains("mandatory providers"));

        let compiler_pin = classify_error(
            Stage::MirExport,
            &anyhow!(
                "the export was read by compiler aaaaaaaaaaaaaaaa, but rattle/COMPILER_HASH pins compiler bbbbbbbbbbbbbbbb"
            ),
        );
        assert_eq!(compiler_pin.category, Category::MismatchedTool);

        let anvil_bad = classify_error(Stage::EvmTest, &anyhow!("/usr/bin/anvil is not Anvil 1.5.1: anvil 0.2.0"));
        assert_eq!(anvil_bad.category, Category::MismatchedTool);

        let bazel_bad = classify_error(Stage::Toolchain, &anyhow!("bazel reports `bazel 7.0.0`"));
        assert_eq!(bazel_bad.category, Category::MismatchedTool);

        let solc_rej = classify_error(Stage::Solc, &anyhow!("solc rejected the generated Yul:\ninjected failure"));
        assert_eq!(solc_rej.category, Category::CodegenError);
        assert_eq!(solc_rej.category.exit_code(), 7);
    }

    #[test]
    fn location_display_and_verification_layer_constructors() {
        let full = Location { file: "src/lib.rt".into(), line: Some(4), column: Some(9) };
        let line_only = Location { file: "src/lib.rt".into(), line: Some(4), column: None };
        let file_only = Location { file: "CONTRACT".into(), line: None, column: None };
        assert_eq!(full.to_string(), "src/lib.rt:4:9");
        assert_eq!(line_only.to_string(), "src/lib.rt:4");
        assert_eq!(file_only.to_string(), "CONTRACT");
        assert_eq!(full.json(), json!({ "file": "src/lib.rt", "line": 4, "column": 9 }));

        assert_eq!(VerificationLayer::default(), VerificationLayer::none());
        assert_eq!(VerificationLayer::default().lean_proof, "none");
        assert!(VerificationLayer::unchecked_translation().unchecked_translation);
        assert!(!VerificationLayer::unchecked_translation().checked_build);
        assert!(VerificationLayer::checked_test(true).host_run);
        assert!(!VerificationLayer::checked_test(false).host_run);
        assert!(VerificationLayer::evm_only_test().evm_test);
        assert!(!VerificationLayer::evm_only_test().checked_build);
    }

    #[test]
    fn parse_bazel_rattle_failure_caps_excerpt_to_max_lines() {
        let mut output = String::from("Loading: 1 package\n");
        for i in 1..=2 * MAX_EXCERPT_LINES {
            let _ = writeln!(output, "line {i}");
        }
        output.push_str("error: failed to prove something\n");
        let diag = parse_bazel_rattle_failure(&output, Stage::SourceProof, "//examples/counter:evm", None);
        let excerpt = diag.details.as_ref().unwrap()["raw_excerpt"].as_str().unwrap();
        assert_eq!(excerpt.lines().count(), MAX_EXCERPT_LINES);
        assert!(excerpt.contains("error: failed to prove something"));
        assert!(!excerpt.contains("Loading:"));
    }

    #[test]
    fn parse_bazel_rattle_failure_keeps_syntax_error_under_keep_going() {
        let output = "\
ERROR: /repo/rattle/gen/project/first_counter/BUILD.bazel:5:15: Running the mir step of //gen/project/first_counter:first_counter failed: (Exit 1): rattle failed
error: expected an expression
 --> gen/project/first_counter/src/lib.rt:9:1
  |
9 | }
  | ^
ERROR: /repo/rattle/gen/project/first_counter/BUILD.bazel:5:15: Checking the theorem of //gen/project/first_counter:first_counter.tests failed: (Exit 1): rattle failed
error: expected an expression
 --> gen/project/first_counter/src/lib.rt:9:1
ERROR: /repo/rattle/gen/project/first_counter/BUILD.bazel:5:15: Checking the theorem of //gen/project/first_counter:first_counter failed: (Exit 1): rattle failed
";
        let diag = parse_bazel_rattle_failure(
            output,
            Stage::SourceProof,
            "//gen/project/first_counter:evm",
            Some("gen/project/first_counter/"),
        );
        assert_eq!(diag.category, Category::SyntaxError);
        assert_eq!(diag.category.exit_code(), 4);
        assert_eq!(diag.obligation, None);
        assert_eq!(diag.location, Some(Location { file: "src/lib.rt".into(), line: Some(9), column: Some(1) }));
    }

    #[test]
    fn parse_bazel_rattle_failure_distinguishes_config_errors_and_infra_crashes() {
        let missing_fn = "\
ERROR: /work/rattle/gen/project/counter/BUILD.bazel:5:1: Exporting //gen/project/counter:counter for the EVM failed: (Exit 1)
error: counter.rtm has no function counter::does_not_exist
";
        let diag = parse_bazel_rattle_failure(missing_fn, Stage::SourceProof, "//gen/project/counter:evm", None);
        assert_eq!(diag.category, Category::ConfigError);
        assert_eq!(diag.category.exit_code(), 4);
        assert_eq!(diag.stage, Stage::Config);
        assert_eq!(diag.obligation, None);

        let missing_input = "ERROR: missing input file '//gen/project/foo:src/lib.rt'\n";
        let diag = parse_bazel_rattle_failure(missing_input, Stage::SourceProof, "//gen/project/foo:evm", None);
        assert_eq!(diag.category, Category::ConfigError);
        assert_eq!(diag.category.exit_code(), 4);
        assert_eq!(diag.stage, Stage::Config);

        let link = "\
ERROR: /cache/external/rules_rust+/util/process_wrapper/BUILD.bazel:5:36: Compiling Rust (without process_wrapper) bin process_wrapper (6 files) [for tool] failed: (Exit 1): bootstrap_process_wrapper.sh failed: error executing Rustc command
error: linking with `/usr/bin/gcc` failed: exit status: 1
error: aborting due to 1 previous error
";
        let diag = parse_bazel_rattle_failure(link, Stage::SourceProof, "//gen/project/foo:evm", None);
        assert_eq!(diag.category, Category::ToolchainConfig);
        assert_eq!(diag.obligation, None);

        let oom = "[2 / 3] Checking the theorem of //gen/project/foo:foo; 9s linux-sandbox\nERROR: Bazel server crashed unexpectedly (OOM)\n";
        let diag = parse_bazel_rattle_failure(oom, Stage::SourceProof, "//gen/project/foo:evm", None);
        assert_eq!(diag.category, Category::InternalError);
        assert_eq!(diag.category.exit_code(), 1);
        assert_eq!(diag.stage, Stage::SourceProof);
        assert_eq!(diag.obligation, None);
    }

    #[test]
    fn diagnostic_builders_remap_prefix_and_report_constructors_work() {
        let mut diag = Diagnostic::new(
            Category::ConfigError,
            Stage::Config,
            "in gen/project/foo/CONTRACT: bad export",
            "Fix CONTRACT.",
        )
        .with_location(Some(Location { file: "gen/project/foo/CONTRACT".into(), line: Some(2), column: Some(1) }))
        .with_cause("gen/project/foo/CONTRACT: 2:1: unknown item")
        .with_details(Some(json!({ "k": "v" })));

        diag.remap_prefix("gen/project/foo/");
        assert_eq!(diag.message, "in CONTRACT: bad export");
        assert_eq!(diag.cause, "CONTRACT: 2:1: unknown item");
        assert_eq!(diag.location.as_ref().unwrap().file, "CONTRACT");

        assert!(matches!(remap_text("src/lib.rt", None), Cow::Borrowed("src/lib.rt")));
        assert!(matches!(remap_text("src/lib.rt", Some("gen/project/foo")), Cow::Borrowed("src/lib.rt")));
        assert!(
            matches!(remap_text("gen/project/foo/src/lib.rt", Some("gen/project/foo/")), Cow::Owned(ref s) if s == "src/lib.rt")
        );

        let tools = ToolVersions {
            barchan: "0.1.0",
            rattle_revision: "abc",
            solc: "0.8.30",
            anvil: "1.5.1",
            bazel: "8.2.1".into(),
        };
        let current = ArtifactReport::current(Path::new("out/foo"), "proved");
        assert_eq!(current.status, "current");
        assert_eq!(current.dir.as_deref(), Some("out/foo"));
        assert_eq!(current.proof_status.as_deref(), Some("proved"));
        assert!(!current.preserved);

        let ok =
            Report::success("build", VerificationLayer::checked_build(), tools.clone(), Some(current), json!({"a": 1}));
        assert!(ok.ok);
        assert_eq!(ok.exit_code, 0);
        assert_eq!(ok.json()["result"], json!({"a": 1}));

        let err = Report::failure("build", tools, None, diag);
        assert!(!err.ok);
        assert_eq!(err.exit_code, Category::ConfigError.exit_code());
        assert_eq!(err.json()["diagnostic"]["category"], "config_error");

        assert_eq!(classify_doctor_check("could not run solc: No such file", true), Category::MissingTool);
        assert_eq!(classify_doctor_check("could not run solc: No such file", false), Category::ToolchainConfig);
        assert_eq!(classify_doctor_check("bazel reports `bazel 7.0.0`", true), Category::MismatchedTool);
        assert_eq!(classify_doctor_check("setup.bazelrc is missing", false), Category::ToolchainConfig);
    }
}

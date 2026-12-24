//! `barchan lsp` (RFC 0031): a language server for Rattle source, `.barchan` programs and `CONTRACT` files.
//!
//! One thread owns all state. It reads events: messages from the editor, results from checks and the passing of
//! time. Each edit cancels the checks of older text, so a result always belongs to the text it is shown on. The
//! checks here are advice while typing. Only `barchan build` gives a verdict.

mod checks;
mod files;
mod findings;
mod names;
mod program;
mod programs;
mod queries;
mod rpc;
mod scratch;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

use anyhow::{Context, Result};
use serde_json::{Value, json};

use self::checks::{Availability, Check, Inputs, Job, Output, Toolchain};
use self::files::{Document, Files, edit, offset, range, uri_to_path};
use self::findings::{Finding, Layer, Place, Severity};
use self::names::World;
use self::programs::{Programs, is_program};
use self::queries::Query;
use self::rpc::Frame;
use self::scratch::Scratch;
use crate::artifacts::{self, sha256_hex};
use crate::declare;
use crate::diagnostics::{Category, Diagnostic};
use crate::format::{self, Language};
use crate::inputs;
use crate::lang::publish;
use crate::project::{self, ArtifactStatus, Freshness, MANIFEST_FILE, ProjectManifest};
use crate::syntax::{LineIndex, Span};
use crate::workspace::{self, lock};
use crate::wrapper;

/// How long typing must pause before the front end runs, and then before the prover does.
const TYPES_PAUSE: Duration = Duration::from_millis(50);
const PROOF_PAUSE: Duration = Duration::from_millis(400);
/// How often to look for changes on disk, such as a build that finished in a terminal.
const DISK_POLL: Duration = Duration::from_secs(1);

/// The external tools and where Rattle's module is.
pub struct Config {
    pub formatter: PathBuf,
    pub bazel: PathBuf,
    pub bazel_output_base: Option<PathBuf>,
}

enum Event {
    Frame(Result<Frame>),
    Checked { root: PathBuf, revision: String, check: Check, result: Result<Output>, took: Duration },
    Prepared { root: PathBuf, result: Result<Toolchain> },
}

/// A crate with an open file.
struct Project {
    root: PathBuf,
    /// Its name, or why its manifest cannot be read.
    manifest: Result<ProjectManifest, String>,
    toolchain: Option<Toolchain>,
    /// Why the project cannot be checked, and why the text as it is could not be: a file that cannot be read, or a
    /// check that did not run. An editor must show both, since no errors would otherwise read as success. The next
    /// look at the text decides the second one anew.
    blocked: Option<String>,
    stopped: Option<String>,
    /// The digest of the manifest for which Bazel wrote the prover's options.
    prepared: Option<String>,
    preparing: bool,
    /// When to look at the text again, after an edit.
    types_due: Option<Instant>,
    proof_due: Option<Instant>,
    types: Option<Job>,
    proof: Option<Job>,
    /// The digest of the text now, and of the text that each layer's findings are about.
    revision: String,
    /// The text of that digest, so that both checks are of the same one whatever happens on disk meanwhile.
    text: Inputs,
    types_revision: Option<String>,
    proof_revision: Option<String>,
    types_found: Vec<Finding>,
    proof_found: Vec<Finding>,
    build: Option<ArtifactStatus>,
    /// Why the workspace's lock refuses a build of the project, and what to do about it.
    locked_out: Option<String>,
    /// The files and directories that decide `locked_out`, in the project and in its workspace.
    lock_inputs: BTreeSet<PathBuf>,
    /// What the files on disk looked like at the last look.
    stamp: Stamp,
    /// What the editor shows now: each document's version and diagnostics.
    published: Shown,
    /// Where the checks run, from the first one on.
    scratch: Option<Scratch>,
}

/// What an editor shows: each document's version and diagnostics.
type Shown = BTreeMap<PathBuf, (Option<i64>, Vec<Value>)>;

/// Files on disk, each with its time unless it cannot be read.
type Stamp = Vec<(PathBuf, Option<SystemTime>)>;

struct Server<W> {
    config: Config,
    output: W,
    events: Sender<Event>,
    files: Files,
    projects: BTreeMap<PathBuf, Project>,
    programs: Programs,
    initialized: bool,
    shut_down: bool,
}

/// Serves one editor until it says `exit` or closes the input. Returns whether it asked to shut down first.
pub fn serve(input: impl Read + Send + 'static, output: impl Write, config: Config) -> Result<bool> {
    let (events, inbox) = mpsc::channel();
    let frames = events.clone();
    thread::spawn(move || {
        let mut input = BufReader::new(input);
        loop {
            let frame = rpc::read(&mut input);
            let last = !matches!(frame, Ok(Frame::Message(_) | Frame::Malformed(_)));
            if frames.send(Event::Frame(frame)).is_err() || last {
                return;
            }
        }
    });
    let mut server = Server {
        config,
        output,
        events,
        files: Files::default(),
        projects: BTreeMap::new(),
        programs: Programs::default(),
        initialized: false,
        shut_down: false,
    };
    let mut poll = Instant::now() + DISK_POLL;
    loop {
        let now = Instant::now();
        if now >= poll {
            server.look_at_disk(false)?;
            poll = now + DISK_POLL;
        }
        server.run_due(now)?;
        let due = server
            .projects
            .values()
            .flat_map(|p| [p.types_due, p.proof_due])
            .flatten()
            .chain(server.programs.due)
            .min();
        let wait = due.map_or(poll, |d| d.min(poll)).saturating_duration_since(Instant::now());
        match inbox.recv_timeout(wait) {
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => unreachable!("the server holds a sender"),
            Ok(Event::Frame(Ok(Frame::End))) => return Ok(false),
            Ok(Event::Frame(Ok(Frame::Malformed(why)))) => {
                server.send(rpc::error(&Value::Null, rpc::PARSE_ERROR, &format!("not JSON: {why}")))?;
            }
            Ok(Event::Frame(Ok(Frame::Message(message)))) => {
                if server.message(&message)? {
                    return Ok(server.shut_down);
                }
            }
            // Without a readable header there is no telling where the next message starts.
            Ok(Event::Frame(Err(e))) => {
                server.send(rpc::error(&Value::Null, rpc::PARSE_ERROR, &format!("{e:#}")))?;
                return Err(e);
            }
            Ok(Event::Checked { root, revision, check, result, took }) => {
                server.checked(&root, revision, check, result, took)?;
            }
            Ok(Event::Prepared { root, result }) => server.prepared(&root, result)?,
        }
    }
}

impl<W> Drop for Server<W> {
    fn drop(&mut self) {
        // Their processes write to the scratch directories that are about to go.
        self.projects.values_mut().for_each(Project::stop_checks);
    }
}

/// The directory of the crate that holds the file: the nearest with a manifest, or an in-repository crate.
fn root_of(path: &Path) -> Option<PathBuf> {
    let dirs = || path.ancestors().skip(1);
    let crate_dir = |d: &&Path| d.join("BUILD.bazel").is_file() && d.join("src").is_dir();
    dirs().find(|d| d.join(MANIFEST_FILE).is_file()).or_else(|| dirs().find(crate_dir)).map(Path::to_owned)
}

impl Project {
    fn open(root: &Path) -> Self {
        Self {
            root: root.to_owned(),
            manifest: Err(String::new()),
            toolchain: None,
            blocked: None,
            stopped: None,
            prepared: None,
            preparing: false,
            types_due: Some(Instant::now()),
            proof_due: None,
            types: None,
            proof: None,
            revision: String::new(),
            text: Inputs::new(),
            types_revision: None,
            proof_revision: None,
            types_found: vec![],
            proof_found: vec![],
            build: None,
            locked_out: None,
            lock_inputs: BTreeSet::new(),
            stamp: vec![],
            published: BTreeMap::new(),
            scratch: None,
        }
    }

    fn stop_checks(&mut self) {
        for job in [self.types.take(), self.proof.take()].into_iter().flatten() {
            job.stop();
        }
    }

    /// The crate's files as the editor has them. `CONTRACT` and the manifest are not among Rattle's inputs.
    fn inputs(&self, files: &Files) -> Result<Inputs> {
        let mut inputs = inputs::collect_crate_files(&self.root, Some(vec![]))?;
        for (path, document) in &files.open {
            if let Ok(relative) = path.strip_prefix(&self.root)
                && (inputs.contains_key(relative) || relative.starts_with("src"))
            {
                inputs.insert(relative.to_owned(), document.text.clone().into_bytes());
            }
        }
        inputs.retain(|path, _| path.components().count() > 1);
        Ok(inputs)
    }

    /// The files whose change on disk matters, with their times.
    fn look(&self) -> Stamp {
        let mut paths = inputs::source_tree(&self.root);
        paths.extend([MANIFEST_FILE, declare::FILE].map(|f| self.root.join(f)));
        paths.extend(self.build_file());
        paths.extend(self.lock_inputs.iter().cloned());
        stamp(paths)
    }

    /// Whether the text is not the one that was looked at last, whatever the times of its files say.
    fn differs(&self, files: &Files) -> bool {
        self.stopped.is_some() || self.inputs(files).map_or(true, |inputs| digest(&inputs) != self.revision)
    }

    /// Compares the workspace's lock with what the project reads, and notes which files that depends on.
    fn compare_lock(&mut self) {
        (self.locked_out, self.lock_inputs) = (None, BTreeSet::new());
        let Ok(dir) = project::canonical_dir(&self.root) else { return };
        let is_program = wrapper::is_program(&dir).unwrap_or(false);
        let names = if is_program { inputs::program_files(&dir).map(|f| f.names) } else { Ok(BTreeSet::new()) };
        let names = names.unwrap_or_default();
        for name in workspace::watched_files(&dir, &names).iter().chain(&names) {
            let path = dir.join(name);
            // A new file shows in the time of its directory.
            self.lock_inputs.extend(path.parent().map(Path::to_owned));
            self.lock_inputs.insert(path);
        }
        self.locked_out = lock::require_project(&dir, None).err().and_then(|e| {
            let refusal = e.downcast_ref::<Diagnostic>().filter(|d| d.category == Category::LockMismatch)?;
            Some(format!("`barchan build` refuses this project: {}. {}", refusal.message, refusal.next_action))
        });
    }

    fn build_file(&self) -> Option<PathBuf> {
        let manifest = self.manifest.as_ref().ok()?;
        Some(self.root.join(&manifest.out).join(&manifest.name).join("build.json"))
    }

    /// Rereads the manifest, the build's state and the toolchain. Returns whether Bazel must prepare the last.
    fn refresh(&mut self) -> bool {
        let built = |p: &Self| {
            p.stamp.iter().find(|(path, _)| Some(path) == p.build_file().as_ref()).and_then(|(_, time)| *time)
        };
        let before = built(self);
        self.compare_lock();
        self.stamp = self.look();
        if built(self) != before {
            // A build may have replaced the interfaces that the findings rest on.
            self.types_revision = None;
            self.proof_revision = None;
        }
        self.build = project::inspect_target(&self.root, None, None, true).ok().map(|t| t.status);
        self.blocked = None;
        self.toolchain = None;
        if !self.root.join(MANIFEST_FILE).is_file() {
            self.manifest = Err(format!("{} has no {MANIFEST_FILE}", self.root.display()));
            self.blocked = Some(format!("this crate has no {MANIFEST_FILE}, which the editor's checks need"));
            return false;
        }
        self.manifest = ProjectManifest::load(&self.root).map_err(|e| format!("{:#}", e.root_cause()));
        let Ok(manifest) = &self.manifest else {
            self.blocked = Some(format!("{MANIFEST_FILE} is not valid"));
            return false;
        };
        if !self.root.join("src/lib.rt").is_file() {
            self.blocked = Some("this project has no src/lib.rt".to_owned());
            return false;
        }
        let digest = std::fs::read(self.root.join(MANIFEST_FILE)).map(|b| sha256_hex(&b)).ok();
        if self.prepared.is_none() && checks::is_current(&self.root, &manifest.name) {
            // An earlier session prepared them.
            self.prepared = digest.clone();
        }
        match checks::find(&self.root, &manifest.name) {
            Availability::Ready(toolchain) if self.prepared == digest => self.toolchain = Some(toolchain),
            Availability::Ready(_) | Availability::Unprepared => {
                // The manifest names the dependencies, so its options may have changed with it.
                self.blocked = Some("the checks are being prepared".to_owned());
                let start = !self.preparing && self.prepared != digest;
                if start {
                    self.prepared = digest;
                    self.preparing = true;
                }
                return start;
            }
            Availability::NeverBuilt => {
                self.blocked = Some(format!(
                    "this project has never been built here, so there is no core interface to check against; run \
                     `barchan build {}`",
                    self.root.display()
                ));
            }
        }
        false
    }

    /// Whether the front end's findings are about the text as it is.
    fn types_are_current(&self) -> bool {
        let known = self.types_revision.as_ref() == Some(&self.revision);
        self.types_due.is_none() && (self.toolchain.is_none() || self.stopped.is_some() || known)
    }

    /// Everything to show, in the order of the layers.
    fn findings(&self, files: &Files) -> Vec<Finding> {
        let mut out = vec![];
        let own = || files.open.keys().filter(|p| self.shows(p));
        if let Some(why) = self.blocked.as_ref().or(self.stopped.as_ref()) {
            let message = format!("types and proofs are not being checked: {why}");
            let sources = own().filter(|p| Language::of(p) == Some(Language::Rattle));
            out.extend(sources.map(|p| note(Layer::Types, Severity::Warning, p, message.clone())));
        } else {
            out.extend(self.types_found.iter().cloned());
            out.extend(self.proof_found.iter().cloned());
        }
        if let (Err(why), true) = (&self.manifest, self.root.join(MANIFEST_FILE).is_file()) {
            out.push(note(Layer::Configuration, Severity::Error, &self.root.join(MANIFEST_FILE), why.clone()));
        }
        let contract = self.root.join(declare::FILE);
        if let Some(text) = files.text(&contract)
            && let Err(e) = declare::parse(&text)
        {
            out.push(contract_finding(&contract, &text, &format!("{e:#}")));
        }
        if let Some(build) = self.build.as_ref().filter(|_| self.root.join(MANIFEST_FILE).is_file()) {
            for path in own() {
                if let Some(message) = self.build_note(build, path, files) {
                    out.push(note(Layer::Build, Severity::Information, path, message));
                }
            }
        }
        out
    }

    /// Whether this project's findings include those on the file. `Programs` has those on a program's files.
    fn shows(&self, path: &Path) -> bool {
        !is_program(path) && root_of(path).as_ref() == Some(&self.root)
    }

    /// The diagnostic that compares an open program file with the last checked build.
    fn note_on(&self, path: &Path, files: &Files) -> Option<Value> {
        let build = self.build.as_ref().filter(|_| self.root.join(MANIFEST_FILE).is_file())?;
        let note = note(Layer::Build, Severity::Information, path, self.build_note(build, path, files)?);
        diagnostic(&note, files)
    }

    /// How the document compares with the last checked build, unless that build covers its text and the lock allows it.
    fn build_note(&self, build: &ArtifactStatus, path: &Path, files: &Files) -> Option<String> {
        let relative = path.strip_prefix(&self.root).ok()?.display().to_string();
        let unsaved = std::fs::read(path).ok()? != files.open.get(path)?.text.as_bytes();
        let dir = build.dir.display();
        if let Some(why) = &self.locked_out {
            return Some(why.clone());
        }
        let what = match build.status {
            Freshness::Absent => "no checked build exists".to_owned(),
            // A program without an `item` is `unproved`: a build has nothing more to prove about it.
            _ if !matches!(build.proof_status.as_deref(), Some(artifacts::PROVED | publish::UNPROVED)) => {
                format!("{dir} holds no checked build")
            }
            _ if unsaved => format!("the checked build in {dir} does not include these unsaved edits"),
            Freshness::Stale if build.changed_inputs.contains(&relative) => {
                format!("the checked build in {dir} is of an older version of this file")
            }
            Freshness::Stale | Freshness::Current => return None,
        };
        Some(format!("{what}; `barchan build` checks and publishes this text"))
    }
}

fn stamp(paths: impl IntoIterator<Item = PathBuf>) -> Stamp {
    let time = |path: &Path| path.metadata().ok()?.modified().ok();
    let mut out: Stamp = paths
        .into_iter()
        .map(|p| {
            let time = time(&p);
            (p, time)
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// A finding about a whole file, shown at its start.
fn note(layer: Layer, severity: Severity, path: &Path, message: String) -> Finding {
    Finding { layer, severity, place: Place::new(path.to_owned(), Span::new(0, 0)), message, related: vec![] }
}

/// The LSP `Diagnostic` of a finding, unless the text it is about has changed.
fn diagnostic(finding: &Finding, files: &Files) -> Option<Value> {
    // A proof finding outlives the edits that leave its function alone, until the next trial replaces it.
    let span = finding.place.current(files)?;
    let text = files.text(&finding.place.path).unwrap_or_default();
    let related: Vec<Value> = finding
        .related
        .iter()
        .filter_map(|(place, message)| {
            let text = files.text(&place.path)?;
            let location = files.location(&place.path, &text, place.current(files)?);
            Some(json!({ "location": location, "message": message }))
        })
        .collect();
    Some(json!({
        "range": range(&LineIndex::new(&text), span),
        "severity": finding.severity as u8,
        "source": finding.layer.source(),
        "message": finding.message,
        "relatedInformation": related,
    }))
}

/// A `CONTRACT` error, which starts with its line and column, at the word it is about.
fn contract_finding(path: &Path, text: &str, error: &str) -> Finding {
    let mut parts = error.splitn(3, ':');
    let mut number = || parts.next().and_then(|n| n.trim().parse::<usize>().ok());
    let index = LineIndex::new(text);
    let start = match (number(), number()) {
        (Some(line), Some(column)) => index.offset(line, column),
        _ => None,
    };
    let (start, message) = match (start, parts.next()) {
        (Some(start), Some(message)) => (start, message.trim()),
        _ => (0, error),
    };
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let len = text[start..].find(|c| !word(c)).unwrap_or(text.len() - start);
    let span = Span::new(start, start + len.max(text[start..].chars().next().map_or(0, char::len_utf8)));
    Finding {
        layer: Layer::Configuration,
        severity: Severity::Error,
        place: Place::new(path.to_owned(), span),
        message: message.to_owned(),
        related: vec![],
    }
}

impl<W: Write> Server<W> {
    fn send(&mut self, message: Value) -> Result<()> {
        rpc::write(&mut self.output, &message)
    }

    /// Writes to the editor's log, which it shows on request.
    fn log(&mut self, message: &str) -> Result<()> {
        self.send(rpc::notification("window/logMessage", json!({ "type": 3, "message": message })))
    }

    /// Handles one message. Returns whether the session is over.
    fn message(&mut self, message: &Value) -> Result<bool> {
        let id = message.get("id");
        let Some(method) = message["method"].as_str() else {
            // This server sends no requests, so a response is as unexpected as an invalid message.
            if message.get("result").is_none() && message.get("error").is_none() {
                let id = id.cloned().unwrap_or_default();
                self.send(rpc::error(&id, rpc::INVALID_REQUEST, "a message needs a method"))?;
            }
            return Ok(false);
        };
        let params = &message["params"];
        let Some(id) = id else {
            if method == "exit" {
                return Ok(true);
            }
            if self.initialized
                && !self.shut_down
                && let Err(e) = self.notified(method, params)
            {
                self.log(&format!("ignored {method}: {e:#}"))?;
            }
            return Ok(false);
        };
        let reply = if method == "initialize" && !self.initialized {
            self.initialized = true;
            rpc::response(id, capabilities())
        } else if !self.initialized {
            rpc::error(id, rpc::NOT_INITIALIZED, "the first request must be `initialize`")
        } else if self.shut_down || method == "initialize" {
            rpc::error(id, rpc::INVALID_REQUEST, "the session is past that")
        } else if method == "shutdown" {
            self.shut_down = true;
            rpc::response(id, Value::Null)
        } else {
            match self.request(method, params) {
                Ok(result) => rpc::response(id, result),
                Err((code, why)) => rpc::error(id, code, &why),
            }
        };
        self.send(reply)?;
        Ok(false)
    }

    fn request(&mut self, method: &str, params: &Value) -> Result<Value, (i64, String)> {
        let known = [
            "textDocument/formatting",
            "textDocument/definition",
            "textDocument/references",
            "textDocument/hover",
            "textDocument/completion",
            "textDocument/documentSymbol",
        ];
        if !known.contains(&method) {
            return Err((rpc::METHOD_NOT_FOUND, format!("`{method}` is not supported")));
        }
        let invalid = |why: &str| (rpc::INVALID_PARAMS, why.to_owned());
        let uri = params["textDocument"]["uri"].as_str().ok_or_else(|| invalid("no document is named"))?;
        let path = uri_to_path(uri).ok_or_else(|| invalid("the document is not a file"))?;
        let document = self.files.open.get(&path).ok_or_else(|| invalid("the document is not open"))?;
        if method == "textDocument/formatting" {
            return self.format(&path, &document.text);
        }
        if is_program(&path) {
            let at = match method {
                "textDocument/documentSymbol" => 0,
                _ => offset(&document.text, &params["position"]).ok_or_else(|| invalid("no such position"))?,
            };
            self.programs.refresh(&self.files);
            return Ok(self.ask_program(method, &path, at).unwrap_or_default());
        }
        let root = root_of(&path);
        let world = root.map_or_else(World::default, |root| World::load(&root, &self.files));
        let mut query = Query { world: &world, files: &self.files, path: &path, at: 0 };
        if method == "textDocument/documentSymbol" {
            return Ok(query.symbols().into());
        }
        query.at = offset(&document.text, &params["position"]).ok_or_else(|| invalid("no such position"))?;
        Ok(match method {
            "textDocument/definition" => query.definition().into(),
            "textDocument/references" => query.references().into(),
            "textDocument/hover" => query.hover().into(),
            _ => query.completion().into(),
        })
    }

    /// Answers a question about a `.barchan` file. `None` is null.
    fn ask_program(&self, method: &str, path: &Path, at: usize) -> Option<Value> {
        let query = self.programs.query(&self.files, path, at)?;
        // An item is a function of the library that declares it, or else of the crate that the program belongs to.
        let ask_crate = |declared_in: &Path, answer: &dyn Fn(&Query) -> Option<Value>| {
            let root = workspace::item_crate_of(declared_in).or_else(|| root_of(path))?;
            let world = World::load(&root, &self.files);
            answer(&Query { world: &world, files: &self.files, path, at })
        };
        match method {
            "textDocument/definition" => match query.item() {
                // From an item's declaration, go on to the proved function.
                Some((name, file, true)) => ask_crate(file, &|q| q.proved(name)),
                _ => query.definition(),
            },
            "textDocument/references" => Some(program::references(self.programs.all(), &self.files, &query).into()),
            "textDocument/hover" => {
                let proved = query
                    .item()
                    .and_then(|(name, file, _)| ask_crate(file, &|q| q.describe_proved(name).map(Value::from)));
                query.hover(proved.and_then(|p| p.as_str().map(str::to_owned)))
            }
            "textDocument/completion" => Some(query.completion().into()),
            _ => Some(query.symbols().into()),
        }
    }

    /// Returns the edit that lays the document out. Refuses text that does not parse, and says why.
    fn format(&self, path: &Path, text: &str) -> Result<Value, (i64, String)> {
        let refused = |why: String| (rpc::REQUEST_FAILED, why);
        let language = Language::of(path).ok_or_else(|| refused(format!("{} has no formatter", path.display())))?;
        let out = format::format(language, text, &self.config.formatter).map_err(|e| refused(format!("{e:#}")))?;
        if out == text {
            return Ok(json!([]));
        }
        Ok(json!([{ "range": range(&LineIndex::new(text), Span::new(0, text.len())), "newText": out }]))
    }

    fn notified(&mut self, method: &str, params: &Value) -> Result<()> {
        let document = &params["textDocument"];
        let named = || {
            let uri = document["uri"].as_str().context("it names no document")?;
            let path = uri_to_path(uri).with_context(|| format!("{uri} is not a file"))?;
            Ok::<_, anyhow::Error>((uri.to_owned(), path))
        };
        match method {
            "textDocument/didOpen" => {
                let (uri, path) = named()?;
                let version = document["version"].as_i64().context("it has no version")?;
                let text = document["text"].as_str().context("it has no text")?.to_owned();
                self.files.open.insert(path.clone(), Document { uri, version, text });
                self.edited(&path)?;
            }
            "textDocument/didChange" => {
                let (uri, path) = named()?;
                let version = document["version"].as_i64().context("it has no version")?;
                let open = self.files.open.get_mut(&path).with_context(|| format!("{uri} is not open"))?;
                anyhow::ensure!(version > open.version, "version {version} is not after {}", open.version);
                let changes = params["contentChanges"].as_array().context("it has no changes")?;
                // Apply all of them or none, so that a bad change cannot leave a mixture.
                let mut text = open.text.clone();
                changes.iter().try_for_each(|change| edit(&mut text, change))?;
                open.text = text;
                open.version = version;
                self.edited(&path)?;
            }
            "textDocument/didClose" => {
                let (uri, path) = named()?;
                self.files.open.remove(&path).with_context(|| format!("{uri} is not open"))?;
                self.edited(&path)?;
                self.close_unused()?;
            }
            // The client knows of a change, which a file's time need not show.
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => self.look_at_disk(true)?,
            // The protocol lets a server ignore other notifications.
            _ => {}
        }
        Ok(())
    }

    /// Notes that the text of the file changed, and stops the checks of its older text.
    fn edited(&mut self, path: &Path) -> Result<()> {
        if is_program(path) {
            self.programs.due = Some(Instant::now() + TYPES_PAUSE);
        }
        let Some(root) = root_of(path) else { return Ok(()) };
        let project = match self.projects.get_mut(&root) {
            Some(project) => project,
            None => {
                self.projects.insert(root.clone(), Project::open(&root));
                self.refresh(&root);
                self.projects.get_mut(&root).expect("just inserted")
            }
        };
        if is_program(path) {
            return Ok(());
        }
        if path != root.join(declare::FILE) {
            for job in [&project.types, &project.proof].into_iter().flatten() {
                job.cancel();
            }
            project.proof_due = None;
        }
        project.types_due = Some(Instant::now() + TYPES_PAUSE);
        Ok(())
    }

    /// Forgets each project without an open file, and clears what was shown for it.
    fn close_unused(&mut self) -> Result<()> {
        let used: Vec<PathBuf> = self.files.open.keys().filter_map(|p| root_of(p)).collect();
        let unused: Vec<PathBuf> = self.projects.keys().filter(|r| !used.contains(r)).cloned().collect();
        for root in unused {
            let mut project = self.projects.remove(&root).expect("it is a key");
            project.stop_checks();
            for (path, (_, shown)) in std::mem::take(&mut project.published) {
                if !shown.is_empty() {
                    let params = json!({ "uri": self.files.uri(&path), "diagnostics": [] });
                    self.send(rpc::notification("textDocument/publishDiagnostics", params))?;
                }
            }
        }
        Ok(())
    }

    /// Checks again what changed on disk. `told` says that something did, so the texts are compared as well.
    fn look_at_disk(&mut self, told: bool) -> Result<()> {
        let is_changed = |p: &&Project| p.look() != p.stamp || told && p.differs(&self.files);
        let changed: Vec<PathBuf> = self.projects.values().filter(is_changed).map(|p| p.root.clone()).collect();
        for root in changed {
            self.refresh(&root);
            self.projects.get_mut(&root).expect("it is a key").types_due.get_or_insert(Instant::now());
            // A build changes what the notes on its program say.
            self.programs.due.get_or_insert(Instant::now());
        }
        if self.programs.look(&self.files) || told {
            self.programs.forget();
            self.programs.due.get_or_insert(Instant::now());
        }
        Ok(())
    }

    fn refresh(&mut self, root: &Path) {
        let project = self.projects.get_mut(root).expect("the caller has the project");
        if !project.refresh() {
            return;
        }
        let (root, bazel, base) = (root.to_owned(), self.config.bazel.clone(), self.config.bazel_output_base.clone());
        let events = self.events.clone();
        thread::spawn(move || {
            let result = checks::prepare(&root, &bazel, base);
            // The server may have ended.
            let _ = events.send(Event::Prepared { root, result });
        });
    }

    fn prepared(&mut self, root: &Path, result: Result<Toolchain>) -> Result<()> {
        let Some(project) = self.projects.get_mut(root) else { return Ok(()) };
        project.preparing = false;
        self.refresh(root);
        let project = self.projects.get_mut(root).expect("it was there");
        if let Err(e) = result {
            // `prepared` keeps the manifest's digest, so this is retried only after the manifest changes.
            project.toolchain = None;
            project.blocked = Some(format!("preparing the checks failed: {e:#}"));
        }
        project.types_revision = None;
        project.proof_revision = None;
        project.types_due.get_or_insert(Instant::now());
        Ok(())
    }

    /// Starts the checks whose pause is over.
    fn run_due(&mut self, now: Instant) -> Result<()> {
        let is_due = |due: Option<Instant>| due.is_some_and(|d| d <= now);
        if is_due(self.programs.due) {
            self.programs.due = None;
            self.check_programs()?;
        }
        let roots: Vec<PathBuf> = self.projects.keys().cloned().collect();
        for root in roots {
            let project = self.projects.get_mut(&root).expect("it is a key");
            if is_due(project.types_due) {
                project.types_due = None;
                project.stopped = None;
                match project.inputs(&self.files) {
                    Ok(inputs) => {
                        project.revision = digest(&inputs);
                        project.text = inputs;
                        let known = project.types_revision.as_ref() == Some(&project.revision);
                        if project.toolchain.is_some() && !known {
                            self.start(&root, Check::Types)?;
                        } else {
                            // An edit that was undone may have cancelled the trial of this very text.
                            if known && project.types_found.is_empty() {
                                project.proof_due = Some(now + PROOF_PAUSE);
                            }
                            self.publish(&root)?;
                        }
                    }
                    Err(e) => {
                        // No result of an earlier text may take its place.
                        project.revision = String::new();
                        project.proof_due = None;
                        project.stopped = Some(format!("{e:#}"));
                        self.publish(&root)?;
                    }
                }
            }
            let project = self.projects.get_mut(&root).expect("it is a key");
            if is_due(project.proof_due) {
                project.proof_due = None;
                if project.toolchain.is_some() && project.proof_revision.as_ref() != Some(&project.revision) {
                    self.start(&root, Check::Proof)?;
                }
            }
        }
        Ok(())
    }

    /// Checks the programs and shows what it finds. Nothing else runs meanwhile, so the findings are about the text
    /// that the editor has sent.
    fn check_programs(&mut self) -> Result<()> {
        let begun = Instant::now();
        self.programs.refresh(&self.files);
        let took = begun.elapsed();
        let mut found = self.programs.diagnostics(&self.files);
        let errors: usize = found.values().map(Vec::len).sum();
        for path in self.files.open.keys().filter(|p| is_program(p)) {
            let shown = found.entry(path.clone()).or_default();
            let project = root_of(path).and_then(|root| self.projects.get(&root));
            shown.extend(project.and_then(|p| p.note_on(path, &self.files)));
        }
        let version = |path: &Path| self.files.open.get(path).map(|d| d.version);
        let mut shown: Shown = found.into_iter().map(|(path, found)| (path.clone(), (version(&path), found))).collect();
        for path in self.programs.published.keys() {
            shown.entry(path.clone()).or_insert((version(path), vec![]));
        }
        let before = std::mem::replace(&mut self.programs.published, shown.clone());
        // A closed file without errors needs no more messages.
        self.programs.published.retain(|_, (version, found)| version.is_some() || !found.is_empty());
        self.show(&before, shown)?;
        let roots = self.programs.summary();
        if roots.is_empty() {
            return Ok(());
        }
        self.log(&format!("barchan check of {roots}: {errors} errors in {} ms", took.as_millis()))
    }

    /// Starts a check of the text that was looked at last.
    fn start(&mut self, root: &Path, check: Check) -> Result<()> {
        let project = self.projects.get_mut(root).expect("the caller has the project");
        let Some(toolchain) = project.toolchain.clone() else { return Ok(()) };
        let scratch = match &project.scratch {
            Some(scratch) => scratch.path().to_owned(),
            None => match Scratch::claim(root) {
                Ok(scratch) => project.scratch.insert(scratch).path().to_owned(),
                Err(e) => {
                    project.stopped = Some(format!("{e:#}"));
                    return self.publish(root);
                }
            },
        };
        let slot = match check {
            Check::Types => &mut project.types,
            Check::Proof => &mut project.proof,
        };
        let (events, root, revision) = (self.events.clone(), root.to_owned(), project.revision.clone());
        let begun = Instant::now();
        *slot = Some(Job::start(check, toolchain, project.text.clone(), scratch, slot.take(), move |result| {
            // The server may have ended.
            let _ = events.send(Event::Checked { root, revision, check, result, took: begun.elapsed() });
        }));
        Ok(())
    }

    fn checked(
        &mut self,
        root: &Path,
        revision: String,
        check: Check,
        result: Result<Output>,
        took: Duration,
    ) -> Result<()> {
        let Some(project) = self.projects.get_mut(root) else { return Ok(()) };
        // The text may have changed after the check ended and before we got here.
        if project.types_due.is_some() || project.revision != revision {
            return Ok(());
        }
        let layer = match check {
            Check::Types => Layer::Types,
            Check::Proof => Layer::Proof,
        };
        let found = match result {
            Ok(Output { passed: true, .. }) => vec![],
            Ok(Output { text, .. }) => findings::read(layer, &text, root, &World::load(root, &self.files)),
            Err(e) => {
                project.stopped = Some(format!("{e:#}"));
                return self.publish(root);
            }
        };
        let summary = format!(
            "{} of {}: {} in {} ms",
            layer.source(),
            root.display(),
            match found.len() {
                0 if check == Check::Proof => "every goal passed, without a verdict".to_owned(),
                0 => "no errors".to_owned(),
                n => format!("{n} errors"),
            },
            took.as_millis()
        );
        match check {
            Check::Types => {
                project.types_revision = Some(revision);
                // The prover needs a crate that type-checks.
                if found.is_empty() {
                    project.proof_due = Some(Instant::now() + PROOF_PAUSE);
                }
                project.types_found = found;
            }
            Check::Proof => {
                project.proof_revision = Some(revision);
                project.proof_found = found;
            }
        }
        self.publish(root)?;
        self.log(&summary)
    }

    /// Shows the project's findings on the text as it is, if they are about that text.
    fn publish(&mut self, root: &Path) -> Result<()> {
        let project = self.projects.get_mut(root).expect("the caller has the project");
        if !project.types_are_current() {
            return Ok(());
        }
        let mut shown: Shown = BTreeMap::new();
        for path in project.published.keys().chain(self.files.open.keys().filter(|p| project.shows(p))) {
            shown.entry(path.clone()).or_insert((self.files.open.get(path).map(|d| d.version), vec![]));
        }
        for finding in project.findings(&self.files) {
            let Some(diagnostic) = diagnostic(&finding, &self.files) else { continue };
            let version = self.files.open.get(&finding.place.path).map(|d| d.version);
            shown.entry(finding.place.path).or_insert((version, vec![])).1.push(diagnostic);
        }
        let before = std::mem::replace(&mut project.published, shown.clone());
        self.show(&before, shown)
    }

    /// Sends what differs from what the editor shows.
    fn show(&mut self, before: &Shown, shown: Shown) -> Result<()> {
        for (path, (version, diagnostics)) in shown {
            if before.get(&path) == Some(&(version, diagnostics.clone())) {
                continue;
            }
            let mut params = json!({ "uri": self.files.uri(&path), "diagnostics": diagnostics });
            if let Some(version) = version {
                params["version"] = version.into();
            }
            self.send(rpc::notification("textDocument/publishDiagnostics", params))?;
        }
        Ok(())
    }
}

fn digest(inputs: &Inputs) -> String {
    let lines: Vec<String> = inputs.iter().map(|(p, b)| format!("{} {}\n", sha256_hex(b), p.display())).collect();
    sha256_hex(lines.concat().as_bytes())
}

fn capabilities() -> Value {
    json!({
        "capabilities": {
            "positionEncoding": "utf-16",
            "textDocumentSync": { "openClose": true, "change": 2, "save": true },
            "documentFormattingProvider": true,
            "definitionProvider": true,
            "referencesProvider": true,
            "hoverProvider": true,
            "completionProvider": { "triggerCharacters": [":", "."] },
            "documentSymbolProvider": true,
        },
        "serverInfo": { "name": "barchan", "version": env!("CARGO_PKG_VERSION") },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An editor can edit after a check has ended and before the server reads its result.
    #[test]
    fn a_result_for_older_text_is_not_shown() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir(root.join("src")).unwrap();
        std::fs::write(root.join("src/lib.rt"), "").unwrap();
        std::fs::write(root.join(MANIFEST_FILE), "{}").unwrap();
        let config = Config { formatter: PathBuf::new(), bazel: PathBuf::new(), bazel_output_base: None };
        let mut server = Server {
            config,
            output: vec![],
            events: mpsc::channel().0,
            files: Files::default(),
            projects: BTreeMap::new(),
            programs: Programs::default(),
            initialized: true,
            shut_down: false,
        };
        let uri = format!("file://{}", root.join("src/lib.rt").display());
        let send = |server: &mut Server<Vec<u8>>, method: &str, params: Value| {
            server.message(&json!({ "jsonrpc": "2.0", "method": method, "params": params })).unwrap();
        };
        let edit = |server: &mut Server<Vec<u8>>, version: i64| {
            let document = json!({ "uri": uri, "version": version });
            let text = json!([{ "text": format!("// {version}\n") }]);
            send(server, "textDocument/didChange", json!({ "textDocument": document, "contentChanges": text }));
        };
        let settle = |server: &mut Server<Vec<u8>>| {
            server.run_due(Instant::now() + TYPES_PAUSE).unwrap();
            // Without Rattle here, the only results are the ones below.
            let project = server.projects.get_mut(root).unwrap();
            project.blocked = None;
            project.revision.clone()
        };
        let deliver = |server: &mut Server<Vec<u8>>, revision: &str, text: &str| {
            let result = Ok(Output { passed: false, text: text.to_owned() });
            server.checked(root, revision.to_owned(), Check::Types, result, Duration::ZERO).unwrap();
        };
        let shows = |server: &Server<Vec<u8>>, text: &str| String::from_utf8_lossy(&server.output).contains(text);

        let document = json!({ "uri": uri, "version": 1, "languageId": "rattle", "text": "// 1\n" });
        send(&mut server, "textDocument/didOpen", json!({ "textDocument": document }));
        let first = settle(&mut server);
        edit(&mut server, 2);
        deliver(&mut server, &first, "before the server looks at the edit");
        let second = settle(&mut server);
        assert_ne!(first, second);
        assert!(!shows(&server, "before the server looks"));
        deliver(&mut server, &first, "after the server looks at the edit");
        assert!(!shows(&server, "after the server looks"));
        deliver(&mut server, &second, "about this text");
        assert!(shows(&server, "about this text"));
    }
}

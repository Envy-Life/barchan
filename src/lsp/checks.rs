//! Runs Rattle on unsaved text: its front end for types, and its prover as a trial.
//!
//! Both read a private copy of the crate, so nothing here can touch `out/` or make an artifact look current. The
//! inputs that a check needs besides the crate, such as `core`'s interface, come from the project's last build.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use anyhow::{Context, Result, bail};

use crate::project::{self, ProjectManifest};
use crate::tools::bazel::Bazel;

/// Where every build of a project puts the core library in its workspace. The interface itself is absent after a build
/// that Bazel's cache served, until the prover's options are written out, which need it.
const CORE_LIBRARY: &str = "bazel-bin/external/rattle+/library/core";

/// The files of a crate that Rattle reads, by their path in the project.
pub type Inputs = BTreeMap<PathBuf, Vec<u8>>;

/// Rattle, and the options that give it a project's dependencies and logic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Toolchain {
    rattle: PathBuf,
    crate_name: String,
    interfaces: Vec<PathBuf>,
    /// The options of `rattle theorem`, without the crate's own files.
    theorem: Vec<String>,
}

/// Whether a project's checks can run.
pub enum Availability {
    Ready(Toolchain),
    /// It has been built, but Bazel has yet to write out the prover's options.
    Unprepared,
    NeverBuilt,
}

/// Where Bazel writes the script that rechecks a crate as its author edits it, whose options we reuse.
fn script_path(root: &Path, name: &str) -> PathBuf {
    let package = project::staged_package(name);
    project::overlay_module_dir(root).join("bazel-bin").join(package).join(format!("{name}.dev"))
}

/// Finds the toolchain that the last build of the project at `root` left.
pub fn find(root: &Path, name: &str) -> Availability {
    if !project::overlay_module_dir(root).join(CORE_LIBRARY).is_dir() {
        return Availability::NeverBuilt;
    }
    match Toolchain::read(&script_path(root, name), name) {
        Ok(toolchain) => Availability::Ready(toolchain),
        Err(_) => Availability::Unprepared,
    }
}

/// Whether the prover's options are at least as new as the manifest, whose dependencies they name.
pub fn is_current(root: &Path, name: &str) -> bool {
    let modified = |path: &Path| path.metadata().and_then(|m| m.modified()).ok();
    modified(&script_path(root, name)) >= modified(&root.join(project::MANIFEST_FILE))
}

/// Has Bazel write the prover's options for the project's current manifest. Proves nothing.
pub fn prepare(root: &Path, bazel: &Path, output_base: Option<PathBuf>) -> Result<Toolchain> {
    let manifest = ProjectManifest::load(root)?;
    let _lock = project::lock_project(root)?;
    let module = project::overlay_module_dir(root);
    let staged = project::stage(root, &manifest, &module, false)?;
    let cache = project::default_bazel_cache_dir();
    let bazel =
        Bazel::new(module, bazel.to_owned()).with_output_base(output_base).with_overlay_cache(false, cache.as_deref());
    bazel.build_outputs(&format!("//{}:{}.dev", staged.krate.package, manifest.name), &[])?;
    Toolchain::read(&script_path(root, &manifest.name), &manifest.name)
}

impl Toolchain {
    fn read(script: &Path, name: &str) -> Result<Self> {
        let text = fs::read_to_string(script).with_context(|| format!("could not read {}", script.display()))?;
        // The script runs in `_main` of its runfiles, and its paths are relative to that.
        let mut runfiles = script.as_os_str().to_owned();
        runfiles.push(".runfiles/_main");
        Self::parse(&text, Path::new(&runfiles), name).with_context(|| format!("unexpected {}", script.display()))
    }

    fn parse(script: &str, base: &Path, name: &str) -> Result<Self> {
        let (program, rest) = script
            .lines()
            .find_map(|l| l.strip_prefix("./")?.split_once(" theorem "))
            .context("it runs no `rattle theorem`")?;
        let mut words = quoted_words(rest);
        // The last word is the crate's root file.
        words.pop();
        let mut interfaces = vec![];
        let mut theorem = vec![];
        let mut words = words.into_iter();
        while let Some(option) = words.next() {
            let mut value = || words.next().with_context(|| format!("`{option}` has no value"));
            let value = match option.as_str() {
                // The crate's own files are given anew for each run, since an author adds and removes them.
                "--spec" | "--antt" => {
                    value()?;
                    continue;
                }
                "--interface" => {
                    let path = base.join(value()?);
                    interfaces.push(path.clone());
                    Some(path.display().to_string())
                }
                "--logic-hashes" | "--checked-logic" | "--codegen-interface" | "--contracts" | "--records" => {
                    Some(base.join(value()?).display().to_string())
                }
                "--logic" => {
                    let entry = value()?;
                    let (name, dir) = entry.split_once('=').context("`--logic` has no directory")?;
                    Some(format!("{name}={}", base.join(dir).display()))
                }
                _ => None,
            };
            theorem.push(option);
            theorem.extend(value);
        }
        if let Some(missing) = interfaces.iter().find(|i| !i.is_file()) {
            bail!("{} is missing", missing.display());
        }
        Ok(Self { rattle: base.join(program), crate_name: name.to_owned(), interfaces, theorem })
    }

    /// Type-checks the crate copied to `dir`.
    fn types(&self, dir: &Path) -> Command {
        let mut c = Command::new(&self.rattle);
        c.current_dir(dir).args(["mir", "--threads", "1", "--crate-name", &self.crate_name]);
        c.arg("--output").arg(dir.with_extension("rtm"));
        for interface in &self.interfaces {
            c.arg("--interface").arg(interface);
        }
        c.arg("src/lib.rt");
        c
    }

    /// Tries to prove the crate copied to `dir`, whose cache from the last trial is beside it.
    fn proof(&self, dir: &Path, inputs: &Inputs) -> Command {
        let threads = thread::available_parallelism().map_or(1, |n| n.get().min(12));
        let mut c = Command::new(&self.rattle);
        c.current_dir(dir).args(["theorem", "--threads", &threads.to_string(), "--untracked"]);
        c.arg("--output").arg(dir.with_extension("theorem")).args(&self.theorem);
        for path in inputs.keys().filter(|p| p.extension().is_some_and(|e| e == "antt")) {
            let file = path.display().to_string();
            // As Rattle's `antt_name` in bazel/proofs.bzl names them.
            if let Some(name) = file.strip_prefix("proofs/") {
                c.args(["--antt", &format!("{name}={file}")]);
                if name == "Impls.antt" || name.starts_with("Impls/") {
                    c.args(["--spec", &format!("../{file}={file}")]);
                }
            } else if let Some(name) = file.strip_prefix("lemmas/") {
                c.args(["--spec", &format!("Lemmas/{name}={file}")]);
            } else if let Some(name) = file.strip_prefix("specs/") {
                c.args(["--spec", &format!("{name}={file}")]);
            }
        }
        c.arg("src/lib.rt");
        c
    }
}

/// The single-quoted words of a shell command, as Rattle's `dev.bzl` quotes them. Skips anything else.
fn quoted_words(line: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let mut rest = line;
    while let Some((_, after)) = rest.split_once('\'') {
        let (mut word, mut tail) = match after.split_once('\'') {
            Some((word, tail)) => (word.to_owned(), tail),
            None => return out,
        };
        while let Some((more, after)) = tail.strip_prefix("\\''").and_then(|t| t.split_once('\'')) {
            word.push('\'');
            word.push_str(more);
            tail = after;
        }
        out.push(word);
        rest = tail;
    }
    out
}

/// Which check a job runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Check {
    Types,
    Proof,
}

/// What a finished check printed, or why it did not run.
#[derive(Debug)]
pub struct Output {
    pub passed: bool,
    pub text: String,
}

/// A check on its own thread. A project runs one of each kind at a time.
pub struct Job {
    cancelled: Arc<AtomicBool>,
    thread: JoinHandle<()>,
}

impl Job {
    /// Starts `check` on `inputs` in `scratch`, after `previous` has stopped, and calls `done` unless cancelled.
    pub fn start(
        check: Check,
        toolchain: Toolchain,
        inputs: Inputs,
        scratch: PathBuf,
        previous: Option<Job>,
        done: impl FnOnce(Result<Output>) + Send + 'static,
    ) -> Self {
        let cancelled = Arc::new(AtomicBool::new(false));
        let stop = cancelled.clone();
        if let Some(previous) = &previous {
            previous.cancel();
        }
        let thread = thread::spawn(move || {
            // They share the crate's copy and the prover's cache.
            if let Some(previous) = previous {
                previous.stop();
            }
            if let Some(result) = run(check, &toolchain, &inputs, &scratch, &stop).transpose() {
                done(result);
            }
        });
        Self { cancelled, thread }
    }

    /// Asks the job to stop. It then reports nothing.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    /// Cancels the job and waits until its process is gone.
    pub fn stop(self) {
        self.cancel();
        // A panic in the job has already been reported on standard error.
        let _ = self.thread.join();
    }
}

/// `None` if it was cancelled.
fn run(
    check: Check,
    toolchain: &Toolchain,
    inputs: &Inputs,
    scratch: &Path,
    stop: &AtomicBool,
) -> Result<Option<Output>> {
    let dir = scratch.join(match check {
        Check::Types => "types",
        Check::Proof => "proof",
    });
    project::sync_tree(&dir, inputs)?;
    let mut command = match check {
        Check::Types => toolchain.types(&dir),
        Check::Proof => toolchain.proof(&dir, inputs),
    };
    // A file never fills up as a pipe would while we wait.
    let log = dir.with_extension("log");
    let stderr = File::create(&log).with_context(|| format!("could not write {}", log.display()))?;
    command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(stderr);
    let mut child = command.spawn().with_context(|| format!("could not run {}", toolchain.rattle.display()))?;
    let status = loop {
        if stop.load(Ordering::Relaxed) {
            let _ = child.kill();
            child.wait()?;
            return Ok(None);
        }
        match child.try_wait()? {
            Some(status) => break status,
            None => thread::sleep(Duration::from_millis(2)),
        }
    };
    let text = fs::read(&log).with_context(|| format!("could not read {}", log.display()))?;
    Ok(Some(Output { passed: status.success(), text: String::from_utf8_lossy(&text).into_owned() }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_script_gives_the_options_without_the_crates_own_files() {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().join("main");
        fs::create_dir_all(tmp.path().join("r")).unwrap();
        fs::create_dir_all(&base).unwrap();
        let script = "set -eu\n./../r/rattle theorem --threads \"$(nproc)\" \"$@\" '--trial' '--crate-name' 'it'\\''s' \
                      '--logic' 'std=../r/std' '--interface' '../r/core.rti' '--contracts' '../r/c' \
                      '--spec' 'A.antt=p/specs/A.antt' '--antt' 'Lib.antt=p/proofs/Lib.antt' 'p/src/lib.rt'\n";
        assert!(Toolchain::parse(script, &base, "p").is_err(), "the interface is missing");
        fs::write(tmp.path().join("r/core.rti"), "").unwrap();
        let toolchain = Toolchain::parse(script, &base, "p").unwrap();
        let at = |rel: &str| base.join(rel).display().to_string();
        assert_eq!(toolchain.rattle, base.join("../r/rattle"));
        assert_eq!(toolchain.interfaces, [base.join("../r/core.rti")]);
        let expected = [
            "--trial".to_owned(),
            "--crate-name".to_owned(),
            "it's".to_owned(),
            "--logic".to_owned(),
            format!("std={}", at("../r/std")),
            "--interface".to_owned(),
            at("../r/core.rti"),
            "--contracts".to_owned(),
            at("../r/c"),
        ];
        assert_eq!(toolchain.theorem, expected);
        assert!(Toolchain::parse("echo\n", &base, "p").is_err());
    }
}

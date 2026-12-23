//! Standalone replays: a failure with every source it needs, in one file.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Component as PathPart, Path};

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::artifacts::sha256_hex;
use crate::compat::build::{self, Builder, Built, normalize};
use crate::compat::case::{Barchan, Case, Component, DeclaredSource, Observable, ProgramSource, StandIn};
use crate::compat::judge::{Failure, FailureClass, Outcome, Runner, bare_paths};
use crate::compat::reduce;
use crate::compat::suite::Loaded;
use crate::diagnostics::KnownFailure;
use crate::tools::solc::{self, Profile};
use crate::tools::{ScratchDir, anvil};

/// The schema of a replay file.
pub const REPLAY_SCHEMA: &str = "barchan.compat-replay/1";

/// The scenario's name among a replay's files.
const SCENARIO: &str = "scenario";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Replay {
    schema: String,
    /// The case and step that first showed the failure, before reduction.
    original: Original,
    reduction: Value,
    tools: Value,
    profile: String,
    /// The components taken from Barchan.
    substitution: Vec<String>,
    failure: Recorded,
    /// SHA-256 of each side's creation code, by component. A component that a compiler refused has none.
    code: BTreeMap<String, String>,
    case: Value,
    /// Every source by its name in the replay.
    files: BTreeMap<String, String>,
    /// SHA-256 of each file.
    digests: BTreeMap<String, String>,
    /// The sources that did not exist, which may be the failure.
    missing: BTreeSet<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Original {
    case: String,
    failure: Recorded,
}

/// What a replay must reproduce, in every field.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Recorded {
    class: FailureClass,
    step: Option<usize>,
    observable: Option<Observable>,
    message: String,
    action: Option<String>,
    detail: Option<String>,
    against: Option<String>,
    expected: Value,
    observed: Value,
}

impl Recorded {
    fn of(f: &Failure) -> Recorded {
        let d = f.first.as_ref();
        // A diagnostic names files where this run had them.
        let bare = |v: &Value| match d.map(|d| d.observable) {
            Some(Observable::Compilation) => with_bare_paths(v),
            _ => v.clone(),
        };
        Recorded {
            class: f.class,
            step: d.map(|d| d.step),
            observable: d.map(|d| d.observable),
            message: bare_paths(&f.message),
            action: f.action.clone(),
            detail: d.map(|d| d.detail.clone()),
            against: d.map(|d| d.against.to_owned()),
            expected: d.map_or(Value::Null, |d| bare(&d.expected)),
            observed: d.map_or(Value::Null, |d| bare(&d.observed)),
        }
    }

    /// Every field in which `seen` is another failure than this one.
    fn departures(&self, seen: &Recorded) -> Vec<String> {
        let fields = |r: &Recorded| serde_json::to_value(r).expect("every key is a string");
        let (recorded, found) = (fields(self), fields(seen));
        let recorded = recorded.as_object().expect("a struct");
        let differs =
            |(k, v): (&String, &Value)| (found[k] != *v).then(|| format!("{k}: recorded {v}, found {}", found[k]));
        recorded.iter().filter_map(differs).collect()
    }
}

fn with_bare_paths(v: &Value) -> Value {
    match v {
        Value::String(s) => bare_paths(s).into(),
        Value::Array(a) => a.iter().map(with_bare_paths).collect(),
        Value::Object(o) => {
            o.iter().map(|(k, v)| (k.clone(), with_bare_paths(v))).collect::<serde_json::Map<_, _>>().into()
        }
        _ => v.clone(),
    }
}

/// The sources of a replay, each under a name that the replay's case uses in place of its path.
#[derive(Default)]
struct Pack {
    files: BTreeMap<String, String>,
    missing: BTreeSet<String>,
}

impl Pack {
    /// Adds `path` and returns its name. A missing file stays missing, because that may be the failure.
    fn file(&mut self, path: &Path) -> Result<String> {
        let base = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let Some(text) = read(path)? else {
            let name = format!("missing/{base}");
            self.missing.insert(name.clone());
            return Ok(name);
        };
        // solc's metadata hash covers the file name, so the replay must keep it.
        let same = self.files.iter().find(|(n, t)| **t == text && n.rsplit('/').next() == Some(&base));
        if let Some((known, _)) = same {
            return Ok(known.clone());
        }
        let name = if self.files.contains_key(&base) { format!("{}/{base}", self.files.len()) } else { base };
        self.files.insert(name.clone(), text);
        Ok(name)
    }

    /// Adds every file of the program `root` of `component` and returns the root's name. The files keep their places
    /// relative to each other, because imports name each other by relative path.
    fn program(&mut self, component: &str, root: &Path) -> Result<String> {
        let (files, missing) = build::program_files(root);
        let mut top = root.parent().unwrap_or(Path::new(""));
        while !files.iter().chain(&missing).all(|f| f.starts_with(top)) {
            top = top.parent().context("the program's files share no directory")?;
        }
        let name = |f: &Path| -> Result<String> {
            Ok(format!("program-{component}/{}", f.strip_prefix(top)?.to_str().context("a file name is not UTF-8")?))
        };
        for f in &files {
            match read(f)? {
                Some(text) => drop(self.files.insert(name(f)?, text)),
                None => drop(self.missing.insert(name(f)?)),
            }
        }
        for f in &missing {
            self.missing.insert(name(f)?);
        }
        name(root)
    }

    /// Adds the sources of the component `name` of the case `l` and returns the component with their names.
    fn component(&mut self, name: &str, c: &Component, l: &Loaded, examples: &Path) -> Result<Component> {
        let at = |path: &str| normalize(&l.dir.join(path));
        let mut c = c.clone();
        c.reference.source = self.file(&at(&c.reference.source))?;
        c.barchan = match c.barchan {
            Some(Barchan::Declared(d)) => {
                let contract = self.file(&at(&d.contract))?;
                Some(Barchan::Declared(DeclaredSource { contract, mir: self.file(&at(&d.mir))? }))
            }
            Some(Barchan::Example(e)) => {
                let contract = self.file(&build::declarations(examples, &e))?;
                Some(Barchan::Declared(DeclaredSource { contract, mir: self.file(&at(&e.mir))? }))
            }
            Some(Barchan::Program(p)) => {
                let program = self.program(name, &at(&p.program))?;
                let mir = p.mir.map(|m| self.file(&at(&m))).transpose()?;
                Some(Barchan::Program(ProgramSource { program, mir }))
            }
            Some(Barchan::Stand(StandIn { mut stand_in })) => {
                stand_in.source = self.file(&at(&stand_in.source))?;
                Some(Barchan::Stand(StandIn { stand_in }))
            }
            other @ (Some(Barchan::Peer(_)) | None) => other,
        };
        Ok(c)
    }
}

/// The text of `path`, or none if there is no such file.
fn read(path: &Path) -> Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).with_context(|| format!("could not read {}", path.display())),
    }
}

/// Reduces a failing slot and packs it with its sources.
pub fn bundle(
    runner: &mut Runner,
    l: &Loaded,
    profile: Profile,
    substitution: &[String],
    failure: &Failure,
) -> Result<Value> {
    let reduced = reduce::reduce(runner, l, profile, substitution, failure);
    let builder = runner.builder();
    let mut pack = Pack::default();
    let mut case = reduced.case.case.clone();
    if let Some(text) = &reduced.case.scenario {
        pack.files.insert(SCENARIO.to_owned(), text.clone());
        case.scenario = Some(SCENARIO.to_owned());
    }
    for (name, c) in &mut case.components {
        *c = pack.component(name, c, l, builder.examples())?;
    }
    for (name, c) in &mut case.created {
        let packed = pack.component(name, &c.component(), l, builder.examples())?;
        (c.reference, c.barchan) = (packed.reference, packed.barchan);
    }
    case.check().context("the replay's case is malformed")?;
    let replay = Replay {
        schema: REPLAY_SCHEMA.to_owned(),
        original: Original { case: l.case.id.clone(), failure: Recorded::of(failure) },
        reduction: json!({
            "steps_before": reduced.steps_before, "steps_after": reduced.steps_after, "runs": reduced.runs,
        }),
        tools: tools(),
        profile: profile.name().to_owned(),
        code: code(builder, &reduced.case, profile, &reduced.substitution),
        substitution: reduced.substitution,
        failure: Recorded::of(&reduced.failure),
        case: serde_json::to_value(&case)?,
        digests: digests(&pack.files),
        files: pack.files,
        missing: pack.missing,
    };
    Ok(serde_json::to_value(&replay)?)
}

/// The digest of the creation code of each component and of each contract that one creates, with those in `substitution` taken from Barchan.
fn code(builder: &Builder, l: &Loaded, profile: Profile, substitution: &[String]) -> BTreeMap<String, String> {
    let digest = |(name, c): (&str, Component)| {
        let built = if l.case.takes_barchan(name, substitution) {
            builder.barchan(&l.dir, &c, profile)
        } else {
            builder.solidity(&l.dir, &c.reference, profile)
        };
        let Built::Unit(u) = built.as_ref() else { return None };
        Some((name.to_owned(), sha256_hex(&u.creation)))
    };
    l.case.builds().into_iter().filter_map(digest).collect()
}

fn digests(files: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    files.iter().map(|(name, text)| (name.clone(), sha256_hex(text.as_bytes()))).collect()
}

fn tools() -> Value {
    json!({ "barchan": env!("CARGO_PKG_VERSION"), "solc": solc::VERSION, "anvil": anvil::VERSION })
}

impl Replay {
    fn read(file: &Path) -> Result<Replay> {
        let text = fs::read_to_string(file).with_context(|| format!("could not read {}", file.display()))?;
        let r: Replay = serde_json::from_str(&text).with_context(|| format!("{} is not a replay", file.display()))?;
        ensure!(r.schema == REPLAY_SCHEMA, "{}: `schema` is not `{REPLAY_SCHEMA}`", file.display());
        ensure!(r.tools == tools(), "{}: recorded with {}, but this build pins {}", file.display(), r.tools, tools());
        Ok(r)
    }

    /// The case, once every source that it names is known to be in the replay.
    fn case(&self) -> Result<Case> {
        for name in self.files.keys().chain(&self.missing) {
            let safe = Path::new(name).components().all(|c| matches!(c, PathPart::Normal(_)));
            ensure!(safe && !name.is_empty(), "unsafe file name `{name}`");
        }
        let digests = digests(&self.files);
        for name in self.files.keys().chain(self.digests.keys()) {
            ensure!(digests.get(name) == self.digests.get(name), "`{name}` is not the file that was recorded");
        }
        let case = Case::parse(&self.case.to_string())?;
        ensure!(case.scenario.is_none() || self.files.contains_key(SCENARIO), "the replay lacks its scenario");
        ensure!(case.substitutions().contains(&self.substitution), "the case has no such substitution");
        for (name, c) in case.builds() {
            self.check_sources(&c).with_context(|| format!("component `{name}`"))?;
        }
        Ok(case)
    }

    /// Fails if `c` would be built from a file outside the replay.
    fn check_sources(&self, c: &Component) -> Result<()> {
        self.check_name(&c.reference.source)?;
        match &c.barchan {
            Some(Barchan::Declared(d)) => {
                self.check_name(&d.contract)?;
                self.check_name(&d.mir)
            }
            Some(Barchan::Example(_)) => bail!("a replay holds the declarations of an example, not its name"),
            Some(Barchan::Program(p)) => {
                self.check_name(&p.program)?;
                self.check_imports(&p.program)?;
                p.mir.iter().try_for_each(|m| self.check_name(m))
            }
            Some(Barchan::Stand(s)) => self.check_name(&s.stand_in.source),
            Some(Barchan::Peer(_)) | None => Ok(()),
        }
    }

    fn check_name(&self, name: &str) -> Result<()> {
        let known = self.files.contains_key(name) || self.missing.contains(name);
        ensure!(known, "`{name}` is not in the replay");
        Ok(())
    }

    /// Follows the imports from the program `root` through the recorded texts, without reading any file.
    fn check_imports(&self, root: &str) -> Result<()> {
        let mut seen = BTreeSet::from([root.to_owned()]);
        let mut next = vec![root.to_owned()];
        while let Some(name) = next.pop() {
            let text = self.files.get(&name).map_or("", String::as_str);
            for import in build::imports(Path::new(&name), text) {
                let import = import.to_str().context("an import is not UTF-8")?.to_owned();
                self.check_name(&import).with_context(|| format!("an import of `{name}`"))?;
                if seen.insert(import.clone()) {
                    next.push(import);
                }
            }
        }
        Ok(())
    }

    /// Why the replay did not show its failure. `changed` names each component that compiles to other code now.
    fn missed(&self, changed: &[String], outcome: &Outcome) -> String {
        let id = &self.original.case;
        let class = outcome.failure.as_ref().map(|f| f.class);
        if self.failure.class == FailureClass::IncorrectRejection
            && !matches!(class, Some(FailureClass::IncorrectRejection | FailureClass::ToolFailure))
        {
            // What the one deployment of a reduced refusal does now says nothing about the case.
            return format!("the refusal is gone, because every program compiles now. Run the case `{id}` again");
        }
        let now = match &outcome.failure {
            None => "it no longer fails".to_owned(),
            Some(f) => match self.failure.departures(&Recorded::of(f)) {
                none if none.is_empty() => "it still fails in the same way".to_owned(),
                departures => format!("it failed differently: {}", departures.join("; ")),
            },
        };
        if changed.is_empty() {
            return now;
        }
        let names = changed.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(" and ");
        format!(
            "{names} compiles to other code than recorded, so the compiler changed, and {now}. If the change was meant \
             to fix this failure, run the case `{id}` again: only a new run can show that it is fixed"
        )
    }
}

/// A failure that a replay showed again.
pub struct Reproduced {
    pub result: Value,
    /// Whether a step ran on a node, rather than only a compiler.
    pub executed: bool,
}

/// Runs the replay in `file`, which needs nothing else but the pinned tools, and returns what it showed. Fails
/// unless the same sources compile to the same code and fail again in every recorded field.
pub fn replay(file: &Path, solc: &Path, anvil_path: &Path) -> Result<Reproduced> {
    let read = || {
        let r = Replay::read(file)?;
        let case = r.case()?;
        let profile = Profile::parse(&r.profile).with_context(|| format!("unknown profile `{}`", r.profile))?;
        Ok((r, case, profile))
    };
    let (r, case, profile) = read().map_err(|e: anyhow::Error| {
        e.context(KnownFailure::config(
            format!("cannot replay {}", file.display()),
            "Pass an unchanged `barchan.compat-replay/1` file that this version of `barchan compat` wrote.",
        ))
    })?;
    solc::check_version(solc)?;
    anvil::check_version(anvil_path)?;
    let scratch = ScratchDir::new("barchan-compat-")?;
    let dir = scratch.path();
    for (name, text) in &r.files {
        let at = dir.join(name);
        fs::create_dir_all(at.parent().expect("a file is in the scratch directory"))?;
        fs::write(at, text)?;
    }
    let l = Loaded { case, dir: dir.to_path_buf(), scenario: r.files.get(SCENARIO).cloned() };
    let builder = Builder::new(dir.to_path_buf(), dir.join("artifacts"), solc.to_path_buf(), BTreeMap::default());
    let rebuilt = code(&builder, &l, profile, &r.substitution);
    let names = l.case.builds().into_iter().map(|(n, _)| n.to_owned());
    let changed: Vec<String> = names.filter(|n| rebuilt.get(n) != r.code.get(n)).collect();
    let outcomes = Runner::new(&builder, anvil_path).case(&l, profile, &[&r.substitution]);
    let [outcome] = <[Outcome; 1]>::try_from(outcomes).ok().context("one substitution has one outcome")?;
    let same = outcome.failure.as_ref().is_some_and(|f| Recorded::of(f) == r.failure);
    ensure!(same && changed.is_empty(), "{} was not reproduced: {}", file.display(), r.missed(&changed, &outcome));
    let result = json!({
        "case": l.case.id, "reproduced": true, "failure": r.failure, "observations": outcome.observations,
    });
    Ok(Reproduced { result, executed: outcome.executed })
}

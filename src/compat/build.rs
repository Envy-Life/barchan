//! Compiles the two sides of a case, once per source and profile.
//!
//! A build ends in one of three ways: code, a rejection that the compiler explains, or a tool failure. A case
//! compares the first two; the third never counts as either side's behavior.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Component as PathPart, Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};

use crate::artifacts::{self, Options, sha256_hex};
use crate::codegen;
use crate::compat::case::{Barchan, Component, ExampleSource, ProgramSource, Solidity};
use crate::foundry;
use crate::lang::{self, publish};
use crate::mir::export::{self, Export};
use crate::mir::validate::validate_export;
use crate::tools::solc::{self, Profile};
use crate::wrapper::WrapperFile;

/// The CONTRACT file name that source maps and manifests use.
const CONTRACT: &str = "CONTRACT";

/// What stands behind a unit's arithmetic, as its own build found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proof {
    /// Solidity, which has none to give.
    Reference,
    /// Built here from a saved MIR export or from a program, without running Rattle.
    Unchecked,
    /// Taken from this directory, whose manifest records the proof of these declarations and whose code recompiles.
    Proved(PathBuf),
}

impl Proof {
    pub fn json(&self) -> Value {
        match self {
            Proof::Reference => json!({ "proof": "reference" }),
            Proof::Unchecked => json!({ "proof": "unchecked" }),
            Proof::Proved(dir) => json!({ "proof": "proved", "directory": dir.display().to_string() }),
        }
    }
}

/// Compiled code ready to deploy.
#[derive(Debug, Clone)]
pub struct Unit {
    /// Creation code. Each unlinked library address is zero until `links` fills it.
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
    /// The offsets in `creation` that take each library's address, by contract name.
    pub links: Links,
    pub proof: Proof,
    origin: Origin,
}

/// Where a unit came from, and so where `outputs` reads its compiler output.
#[derive(Debug, Clone)]
enum Origin {
    /// A contract of a Solidity file. `outputs` compiles the file again, for more than code.
    Solidity {
        path: PathBuf,
        name: String,
        profile: Profile,
        /// solc's `immutableReferences`: where the runtime code holds each immutable.
        immutables: Value,
    },
    /// A published directory and the declarations it was built from.
    Declared(PathBuf, String),
    /// A program's published directory.
    Program(PathBuf),
}

/// How a build ended.
#[derive(Debug, Clone)]
pub enum Built {
    Unit(Unit),
    /// The compiler refused the program, with solc's error codes or none for Barchan's own diagnostics.
    Rejected {
        codes: Vec<String>,
        message: String,
    },
    /// The compiler or its inputs failed, which says nothing about the program.
    Tool(String),
}

type Slot = Arc<OnceLock<Arc<Built>>>;
type FileSlot = Arc<OnceLock<std::result::Result<Value, String>>>;

/// Builds and caches every source of a run.
pub struct Builder {
    /// The suite's `rattle/examples` directory.
    examples: PathBuf,
    /// Where unchecked Barchan artifacts are published.
    out: PathBuf,
    solc: PathBuf,
    /// Proved artifact roots by profile, which replace the unchecked build of each `example`.
    proved: BTreeMap<Profile, PathBuf>,
    cache: Mutex<HashMap<String, Slot>>,
    /// Each Solidity file's code, or why solc failed on it.
    files: Mutex<BTreeMap<(PathBuf, Profile), FileSlot>>,
    /// How each example that a case built turned out.
    built: Mutex<BTreeMap<(Profile, String), Value>>,
}

impl Unit {
    /// Digests that identify the unit in a report.
    pub fn identity(&self) -> Value {
        json!({
            "creation_bytes": self.creation.len(), "creation_sha256": sha256_hex(&self.creation),
            "runtime_bytes": self.runtime.len(), "runtime_sha256": sha256_hex(&self.runtime),
            "provenance": self.proof.json(),
        })
    }

    /// Whether `code` is what this unit's creation code installs. Its immutables hold whatever its constructor stored.
    pub fn installs(&self, code: &[u8]) -> bool {
        let mut code = code.to_vec();
        if let Origin::Solidity { immutables, .. } = &self.origin {
            for place in
                immutables.as_object().into_iter().flatten().flat_map(|(_, p)| p.as_array().into_iter().flatten())
            {
                let at = |k: &str| place[k].as_u64().and_then(|n| usize::try_from(n).ok());
                let range = at("start").zip(at("length")).and_then(|(start, len)| code.get_mut(start..start + len));
                range.into_iter().for_each(|r| r.fill(0));
            }
        }
        code == self.runtime
    }

    /// The compiler output for `outputs` checks: a contract's standard-JSON output with its file's `ast` and
    /// `errors`, or the Foundry artifact of a Barchan unit with solc's names for its code.
    pub fn outputs(&self, solc: &Path) -> Result<Value> {
        let mut v = match &self.origin {
            Origin::Solidity { path, name, profile, .. } => {
                let mut output = compile(solc, path, *profile, &everything())?;
                // It asks for more than the build did, so solc may refuse now what it compiled then.
                if let Some(e) = solc::errors(&output).next() {
                    bail!("solc has no whole output for {}: {}", path.display(), e["formattedMessage"]);
                }
                let file = file_name(path);
                let mut contract = output["contracts"][&file][name].take();
                contract["ast"] = output["sources"][&file]["ast"].take();
                contract["errors"] = output["errors"].take();
                return Ok(contract);
            }
            Origin::Declared(dir, text) => {
                foundry::artifact(&artifacts::published(dir)?, Some((CONTRACT, text)), solc)?
            }
            Origin::Program(dir) => foundry::program_artifact(&publish::published(dir)?, solc)?,
        };
        v["evm"] = json!({
            "bytecode": v["bytecode"], "deployedBytecode": v["deployedBytecode"],
            "methodIdentifiers": v["methodIdentifiers"],
        });
        Ok(v)
    }
}

impl Builder {
    /// A builder for a suite whose examples are in `examples`, publishing into `out`.
    pub fn new(examples: PathBuf, out: PathBuf, solc: PathBuf, proved: BTreeMap<Profile, PathBuf>) -> Builder {
        Builder {
            examples,
            out,
            solc,
            proved,
            cache: Mutex::default(),
            files: Mutex::default(),
            built: Mutex::default(),
        }
    }

    pub fn solc(&self) -> &Path {
        &self.solc
    }

    pub fn examples(&self) -> &Path {
        &self.examples
    }

    /// The Solidity contract `s` of a case in `dir`.
    pub fn solidity(&self, dir: &Path, s: &Solidity, profile: Profile) -> Arc<Built> {
        let path = normalize(&dir.join(&s.source));
        self.cached(format!("sol {} {} {profile}", path.display(), s.contract), || {
            let slot =
                self.files.lock().expect("no panic holds it").entry((path.clone(), profile)).or_default().clone();
            let output =
                slot.get_or_init(|| compile(&self.solc, &path, profile, &code()).map_err(|e| format!("{e:#}")));
            match output {
                Ok(output) => {
                    contract(output, &path, &s.contract, profile).unwrap_or_else(|e| Built::Tool(format!("{e:#}")))
                }
                Err(e) => Built::Tool(e.clone()),
            }
        })
    }

    /// The Barchan side of `component`, or its reference for a peer.
    pub fn barchan(&self, dir: &Path, component: &Component, profile: Profile) -> Arc<Built> {
        let Some(barchan) = &component.barchan else {
            return Arc::new(Built::Tool("the component has a declared gap".to_owned()));
        };
        let (declarations, mir, example) = match barchan {
            Barchan::Peer(_) => return self.solidity(dir, &component.reference, profile),
            Barchan::Stand(s) => return self.solidity(dir, &s.stand_in, profile),
            Barchan::Program(p) => return self.program(dir, p, profile),
            Barchan::Declared(d) => (normalize(&dir.join(&d.contract)), &d.mir, None),
            Barchan::Example(e) => (declarations(&self.examples, e), &e.mir, Some(e.example.as_str())),
        };
        let mir = normalize(&dir.join(mir));
        let built = self.cached(format!("barchan {} {} {profile}", declarations.display(), mir.display()), || {
            let built = match example.and_then(|e| proved_dir(self.proved.get(&profile)?, e)) {
                Some(dir) => self.proved(&dir, &declarations, profile),
                None => self.declared(&declarations, &mir, profile),
            };
            built.unwrap_or_else(|e| Built::Tool(format!("{e:#}")))
        });
        if let Some(example) = example {
            let proof = match built.as_ref() {
                Built::Unit(u) => u.proof.json(),
                Built::Rejected { message, .. } | Built::Tool(message) => {
                    json!({ "proof": "not-built", "why": message })
                }
            };
            self.built.lock().expect("no panic holds it").insert((profile, example.to_owned()), proof);
        }
        built
    }

    /// What the build of `example` under `profile` showed, if a case needed one.
    pub fn example(&self, profile: Profile, example: &str) -> Value {
        let built = self.built.lock().expect("no panic holds it");
        built.get(&(profile, example.to_owned())).cloned().unwrap_or_else(|| json!({ "proof": "not-built" }))
    }

    /// The program `p` of a case in `dir`, with its items over an unchecked MIR export.
    fn program(&self, dir: &Path, p: &ProgramSource, profile: Profile) -> Arc<Built> {
        let root = normalize(&dir.join(&p.program));
        let mir = p.mir.as_ref().map(|m| normalize(&dir.join(m)));
        self.cached(format!("program {} {mir:?} {profile}", root.display()), || {
            self.compile_program(&root, mir.as_deref(), profile).unwrap_or_else(|e| Built::Tool(format!("{e:#}")))
        })
    }

    fn compile_program(&self, root: &Path, mir: Option<&Path>, profile: Profile) -> Result<Built> {
        // Without its root file there is no program to refuse.
        read(root)?;
        let saved = match mir {
            Some(at) => {
                let bytes = read(at)?;
                Some((parse_export(&bytes, at)?, bytes))
            }
            None => None,
        };
        let export = saved.as_ref().map(|(export, bytes)| (export, bytes.as_slice()));
        let checked = lang::load::load(root).and_then(|loaded| {
            let program = lang::check::check(&loaded)?;
            lang::yul::generate(&program, export.map(|(e, _)| e), profile)?;
            Ok(program)
        });
        let program = match checked {
            Ok(p) => p,
            Err(e) => return Ok(rejected(e)),
        };
        let name = root.file_stem().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let inputs = publish::source_digests(&program.sources);
        let key = sha256_hex(format!("{inputs:?} {:?}", export.map(|(_, bytes)| sha256_hex(bytes))).as_bytes());
        let built = publish::build(&publish::Options {
            program: &program,
            name: &name,
            export,
            out_root: &self.out.join(profile.name()).join(&key[..16]),
            solc: &self.solc,
            profile,
            proof: if export.is_some() { publish::unchecked_proof() } else { publish::no_items_proof() },
            inputs,
        })?;
        let p = publish::published(&built.dir)?;
        Ok(Built::Unit(Unit {
            creation: p.creation,
            runtime: p.runtime,
            links: vec![],
            proof: Proof::Unchecked,
            origin: Origin::Program(built.dir),
        }))
    }

    fn cached(&self, key: String, build: impl FnOnce() -> Built) -> Arc<Built> {
        let slot = self.cache.lock().expect("no panic holds it").entry(key).or_default().clone();
        slot.get_or_init(|| Arc::new(build())).clone()
    }

    /// An unchecked build of declarations over a MIR export.
    fn declared(&self, declarations: &Path, mir: &Path, profile: Profile) -> Result<Built> {
        let (source, bytes) = (read(declarations)?, read(mir)?);
        let text = String::from_utf8(source.clone()).with_context(|| declarations.display().to_string())?;
        let export = parse_export(&bytes, mir)?;
        let wrapper = match WrapperFile::from_declared(source, declarations) {
            Ok(w) => w,
            Err(e) => return Ok(rejected(e)),
        };
        if let Err(e) =
            validate_export(&export).and_then(|()| codegen::contract(&export, Some(&wrapper.wrapper), profile))
        {
            return Ok(rejected(e));
        }
        let key = sha256_hex(&[text.as_bytes(), &bytes].concat());
        let built = artifacts::build(
            &Options {
                export: &export,
                export_bytes: &bytes,
                out_root: &self.out.join(profile.name()).join(&key[..16]),
                solc: &self.solc,
                profile,
                proof: json!({ "status": "unchecked", "note": "conformance build over a saved MIR export (RFC 0029)" }),
                inputs: vec![],
            },
            Some(&wrapper),
        )?;
        published(built.dir, text, Proof::Unchecked)
    }

    /// A proved example of the current declarations, whose published Yul must recompile to its bytes.
    fn proved(&self, dir: &Path, declarations: &Path, profile: Profile) -> Result<Built> {
        artifacts::require_profile(dir, artifacts::check_reproduced(dir, &self.solc)?, profile)?;
        let text = std::fs::read_to_string(declarations)
            .with_context(|| format!("could not read {}", declarations.display()))?;
        let at = dir.join("build.json");
        let manifest: Value = serde_json::from_slice(&std::fs::read(&at)?).with_context(|| at.display().to_string())?;
        ensure!(manifest["proof"]["status"] == "proved", "{} is not a proved build", dir.display());
        let recorded = manifest["inputs"].as_object().into_iter().flatten().find(|(k, _)| k.ends_with("/CONTRACT"));
        let same = recorded.is_some_and(|(_, v)| v["sha256"] == sha256_hex(text.as_bytes()));
        ensure!(same, "{} was not built from {}", dir.display(), declarations.display());
        published(dir.to_path_buf(), text, Proof::Proved(dir.to_path_buf()))
    }
}

fn read(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).with_context(|| format!("could not read {}", path.display()))
}

/// The MIR export in `bytes`, which were read from `path`.
fn parse_export(bytes: &[u8], path: &Path) -> Result<Export> {
    export::parse(std::str::from_utf8(bytes)?).with_context(|| path.display().to_string())
}

/// A refusal with one of Barchan's own diagnostics.
fn rejected(e: anyhow::Error) -> Built {
    Built::Rejected { codes: vec![], message: format!("{e:#}") }
}

/// The directory of `example` in a root of proved artifacts. An example that the root lacks is built unchecked.
fn proved_dir(root: &Path, example: &str) -> Option<PathBuf> {
    Some(root.join(example)).filter(|d| d.exists())
}

fn published(dir: PathBuf, declarations: String, proof: Proof) -> Result<Built> {
    let p = artifacts::published(&dir)?;
    Ok(Built::Unit(Unit {
        creation: p.creation,
        runtime: p.runtime,
        links: vec![],
        proof,
        origin: Origin::Declared(dir, declarations),
    }))
}

/// What running a contract needs of solc. The whole output of a suite's files takes gigabytes.
fn code() -> Value {
    json!({ "*": { "*": [
        "evm.bytecode.object", "evm.bytecode.linkReferences",
        "evm.deployedBytecode.object", "evm.deployedBytecode.linkReferences",
        "evm.deployedBytecode.immutableReferences",
    ] } })
}

/// Every output that solc has, for the checks of `outputs`.
fn everything() -> Value {
    json!({ "*": { "*": ["*", "storageLayout", "transientStorageLayout", "ir", "irOptimized"], "": ["ast"] } })
}

/// The standard-JSON output of one Solidity file for an `outputSelection`.
fn compile(solc: &Path, path: &Path, profile: Profile, selection: &Value) -> Result<Value> {
    let source = std::fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    let input = json!({
        "language": "Solidity",
        "sources": { file_name(path): { "content": source } },
        "settings": {
            "evmVersion": solc::EVM_VERSION,
            "optimizer": profile.optimizer(),
            "outputSelection": selection,
        },
    });
    solc::raw_standard_json(solc, &input)
}

/// The contract `name` of a file's standard-JSON output.
fn contract(output: &Value, path: &Path, name: &str, profile: Profile) -> Result<Built> {
    let errors: Vec<&Value> = solc::errors(output).collect();
    if !errors.is_empty() {
        let field = |e: &Value, k: &str| e[k].as_str().unwrap_or_default().trim().to_owned();
        return Ok(Built::Rejected {
            codes: errors.iter().map(|e| field(e, "errorCode")).collect(),
            message: errors.iter().map(|e| field(e, "formattedMessage")).collect::<Vec<_>>().join("\n"),
        });
    }
    let file = file_name(path);
    let contract = output["contracts"][&file].get(name).with_context(|| {
        let names = output["contracts"][&file].as_object().map(|o| o.keys().cloned().collect::<Vec<_>>());
        format!("{} has no contract `{name}`; it defines {}", path.display(), names.unwrap_or_default().join(", "))
    })?;
    let (creation, links) = linkable(&contract["evm"]["bytecode"])?;
    let (runtime, _) = linkable(&contract["evm"]["deployedBytecode"])?;
    let immutables = contract["evm"]["deployedBytecode"]["immutableReferences"].clone();
    let origin = Origin::Solidity { path: path.to_owned(), name: name.to_owned(), profile, immutables };
    Ok(Built::Unit(Unit { creation, runtime, links, proof: Proof::Reference, origin }))
}

/// Each library that a creation code calls, with the byte offset of one of its placeholders.
type Links = Vec<(String, usize)>;

/// A bytecode with zeros for its library placeholders, and where they are.
fn linkable(code: &Value) -> Result<(Vec<u8>, Links)> {
    let mut text = code["object"].as_str().unwrap_or_default().to_owned();
    let mut links = vec![];
    for (library, places) in
        code["linkReferences"].as_object().into_iter().flatten().flat_map(|(_, l)| l.as_object().into_iter().flatten())
    {
        for place in places.as_array().into_iter().flatten() {
            let start = place["start"].as_u64().context("a link reference without `start`")? as usize;
            text.replace_range(2 * start..2 * start + 40, &"0".repeat(40));
            links.push((library.clone(), start));
        }
    }
    Ok((hex::decode(&text).map_err(|e| anyhow!("solc's bytecode is not hex: {e}"))?, links))
}

fn file_name(path: &Path) -> String {
    path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

/// `path` without `.` and `..`, so that one file has one cache key. The suite has no symlinks to follow.
pub fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            PathPart::CurDir => {}
            PathPart::ParentDir if matches!(out.components().next_back(), Some(PathPart::Normal(_))) => {
                out.pop();
            }
            _ => out.push(part),
        }
    }
    out
}

/// The declarations of the crate `e` in `examples`.
pub fn declarations(examples: &Path, e: &ExampleSource) -> PathBuf {
    examples.join(&e.example).join(CONTRACT)
}

/// The files a component is built from, relative to the case's directory or in `examples`.
pub fn sources(dir: &Path, examples: &Path, c: &Component) -> Vec<PathBuf> {
    let mut out = vec![dir.join(&c.reference.source)];
    match &c.barchan {
        Some(Barchan::Declared(d)) => out.extend([dir.join(&d.contract), dir.join(&d.mir)]),
        Some(Barchan::Example(e)) => out.extend([declarations(examples, e), dir.join(&e.mir)]),
        Some(Barchan::Program(p)) => {
            out.extend(program_files(&normalize(&dir.join(&p.program))).0);
            out.extend(p.mir.iter().map(|m| dir.join(m)));
        }
        Some(Barchan::Stand(s)) => out.push(dir.join(&s.stand_in.source)),
        Some(Barchan::Peer(_)) | None => {}
    }
    out.iter().map(|p| normalize(p)).collect()
}

/// The files of the program whose root is `root`, the root first, and those that it imports but that do not exist.
/// Unlike the loader, this goes on after an import that the compiler refuses, so it lists at least every file that a
/// refused program reads.
pub fn program_files(root: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let (mut files, mut missing) = (vec![normalize(root)], vec![]);
    let mut seen: BTreeSet<PathBuf> = files.iter().cloned().collect();
    let mut next = 0;
    while let Some(file) = files.get(next).cloned() {
        next += 1;
        let text = std::fs::read_to_string(&file).unwrap_or_default();
        for import in imports(&file, &text).into_iter().filter(|i| seen.insert(i.clone())) {
            if import.is_file() { files.push(import) } else { missing.push(import) }
        }
    }
    (files, missing)
}

/// The files that the program file `file`, which holds `text`, imports by name.
pub fn imports(file: &Path, text: &str) -> Vec<PathBuf> {
    // The compiler follows no import of a file that it cannot parse.
    let parsed = lang::syntax::parse(0, text).ok();
    let paths = parsed.into_iter().flat_map(|f| f.imports).map(|i| i.path);
    paths.map(|path| normalize(&file.with_file_name("").join(path))).collect()
}

/// The deployable unit in `built`, or why there is none.
pub fn unit(built: &Built) -> Result<&Unit> {
    match built {
        Built::Unit(u) if u.creation.is_empty() => bail!("the contract is abstract or an interface: it has no code"),
        Built::Unit(u) => Ok(u),
        Built::Rejected { message, .. } => bail!("rejected: {message}"),
        Built::Tool(e) => bail!("{e}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_lists_every_file_it_imports() {
        let tmp = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let at = tmp.path().join(path);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        };
        write("app/c.barchan", "// a lone \" here\nimport { A } from \"../lib/a.barchan\"; contract C is A { }");
        write("lib/a.barchan", "import { B } from \"b.barchan\"; import { G } from \"gone.barchan\";");
        write("lib/b.barchan", "not a program");
        write("lib/unused.barchan", "");
        let (files, missing) = program_files(&tmp.path().join("app/c.barchan"));
        let names = |files: &[PathBuf]| -> Vec<String> {
            files.iter().map(|f| f.strip_prefix(tmp.path()).unwrap().to_str().unwrap().to_owned()).collect()
        };
        assert_eq!(names(&files), ["app/c.barchan", "lib/a.barchan", "lib/b.barchan"]);
        assert_eq!(names(&missing), ["lib/gone.barchan"]);
    }

    #[test]
    fn installed_code_may_differ_only_in_its_immutables() {
        let unit = Unit {
            creation: vec![],
            runtime: vec![1, 0, 0, 4],
            links: vec![],
            proof: Proof::Reference,
            origin: Origin::Solidity {
                path: PathBuf::new(),
                name: String::new(),
                profile: Profile::Default,
                immutables: json!({ "7": [{ "start": 1, "length": 2 }] }),
            },
        };
        assert!(unit.installs(&[1, 8, 9, 4]));
        assert!(!unit.installs(&[1, 8, 9, 5]) && !unit.installs(&[1]) && !unit.installs(&[]));
    }

    #[test]
    fn placeholders_become_links_and_rejections_keep_their_codes() {
        let code = json!({
            "object": format!("60__$aa$__{}00", "0".repeat(32)),
            "linkReferences": { "l.sol": { "L": [{ "start": 1, "length": 20 }] } },
        });
        let (bytes, links) = linkable(&code).unwrap();
        assert_eq!((bytes.len(), bytes[0], links), (22, 0x60, vec![("L".to_owned(), 1)]));
        let output = json!({ "errors": [
            { "severity": "warning", "errorCode": "1" },
            { "severity": "error", "errorCode": "9574", "formattedMessage": "TypeError" },
        ] });
        let built = contract(&output, Path::new("x.sol"), "X", Profile::Default).unwrap();
        let Built::Rejected { codes, .. } = built else { panic!() };
        assert_eq!(codes, ["9574"]);
        assert_eq!(normalize(Path::new("a/b/../../../c/./d")), Path::new("../c/d"));
    }
}

//! Which source each deployed instruction comes from.
//!
//! No build publishes a map. A map is made again from the published build when a tool asks: the generator writes the
//! same Yul with a comment before each part (`origin`), solc compiles it, and the result must be exactly the published
//! bytes. A map that exists therefore describes the deployed code, and one that would not is an error.
//!
//! The Foundry artifact (`foundry`) and the debugger (`debug`) both read a `Map`. solc's own text form is only what
//! they exchange with other tools (`encode`).
//!
//! What a map cannot say, it says so. An instruction may have no origin, when solc made it for itself. A `Shared` origin
//! names a helper that several places use. Under the optimized profile solc also merges equal blocks, and then keeps the
//! origin of one of them; nothing in the code tells which others were merged, so a reader of a failure must not take the
//! origin of a `revert` as its place (`debug` runs the Yul again instead).

pub mod align;
pub mod encode;
pub mod items;
pub mod origin;
pub mod sources;

use std::path::Path;

use anyhow::{Context, Result, bail, ensure};

use crate::artifacts::{self, altered, sha256_hex};
use crate::codegen::{self, Notes, body, yul};
use crate::contract::Plan;
use crate::declare;
use crate::declare::origins::Origins;
use crate::lang::ir::Program;
use crate::lang::source::Span;
use crate::lang::{publish, yul as lang_yul};
use crate::mir::export::Export;
use crate::tools::solc::{self, ImmutableReferences, MappedCode, Profile};
use crate::wrapper::Wrapper;
use encode::Jump;
use items::Items;
use origin::{Marks, Origin, Precision, Role, use_source};
use sources::{SourceText, Sources};

/// The code of one contract, with the origin of each instruction.
#[derive(Debug)]
pub struct Map {
    /// The contract's name for people.
    pub name: String,
    /// The name of its Yul object.
    pub object: String,
    pub profile: Profile,
    /// The files that the spans index. The first is the one that declares the contract.
    pub files: Vec<SourceText>,
    pub origins: Vec<Origin>,
    /// The Yul that solc compiled, whose comments hold each origin's number.
    pub yul: String,
    /// The same contract with every call of a Rattle function in full, if `yul` has word arithmetic in place of one
    /// (RFC 0032). Both revert on the same inputs, and only this one says at which expression. Its numbers are in
    /// `origins` too.
    pub literal: Option<String>,
    pub creation: Code,
    /// With zeros for the immutables.
    pub runtime: Code,
    /// Where `runtime` holds each immutable.
    pub immutables: ImmutableReferences,
    /// Why a Rattle function is only known by its declaration.
    pub unplaced: Vec<String>,
}

#[derive(Debug)]
pub struct Code {
    pub bytes: Vec<u8>,
    /// Those that solc maps. Data after the code has none.
    pub instructions: Vec<Instruction>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instruction {
    pub pc: usize,
    pub op: u8,
    /// The index in `Map::origins`, unless solc made the instruction for no part of the Yul.
    pub origin: Option<usize>,
    pub jump: Jump,
}

/// What a map is made of, before solc runs.
struct Annotated<'a> {
    name: &'a str,
    object: &'a str,
    yul: String,
    literal: Option<String>,
    marks: Marks,
    files: Vec<SourceText>,
    selectors: Vec<[u8; 4]>,
    unplaced: Vec<String>,
}

/// The map of a crate's build. `source` is the `CONTRACT` of a build from a plan, by name and text; without it all but the
/// Rattle functions leads to the published Yul. `rattle` holds the crate's Rattle files, for their expressions.
pub fn of_crate(
    p: &artifacts::Published,
    source: Option<(&str, &str)>,
    rattle: Option<&Sources>,
    solc: &Path,
) -> Result<Map> {
    let name = &p.export.crate_name;
    let yul_name = yul_name(name);
    let marks = Marks::default();
    let (yul, literal, files, unplaced) = match source {
        None => {
            let mut files = vec![SourceText::new(yul_name.clone(), p.yul().to_owned())];
            let mut items = Items::default();
            add_rattle(&mut items, &p.export, rattle, &mut files);
            let functions = &p.export.functions;
            let bodies: Vec<[Vec<String>; 2]> = match rattle {
                Some(_) => functions
                    .iter()
                    .map(|f| [None, Some((&marks, &items))].map(|notes| body::function(f, functions, notes)))
                    .collect(),
                None => vec![],
            };
            let yul = mark_lines(&yul_name, p.yul(), &bodies, &marks);
            (yul, None, files, items.unplaced)
        }
        Some((source, text)) => {
            let (plan, origins) = declaration(p, source, text)?;
            let mut files = vec![SourceText::new(source.to_owned(), text.to_owned())];
            let mut items = Items::declared(&p.export, |f| origins.items.get(f).map(|s| s.mapped()));
            add_rattle(&mut items, &p.export, rattle, &mut files);
            let notes = Notes { marks: &marks, file: &yul_name, origins: &origins, items: &items };
            let yul = |profile| codegen::plan_contract(&plan, &p.export, profile, Some(notes)).map(|(_, yul)| yul);
            let literal = match p.profile {
                Profile::Default => None,
                Profile::Optimized => Some(yul(Profile::Default)).transpose()?,
            };
            (yul(p.profile)?, literal, files, items.unplaced)
        }
    };
    let selectors = p.abi.functions.iter().map(|f| f.selector()).collect();
    let object = &yul::object_name(name);
    let map = Annotated { name, object, yul, literal, marks, files, selectors, unplaced }.compile(p.profile, solc)?;
    ensure_published(&map, &p.creation, &p.runtime)?;
    Ok(map)
}

/// The plan and origins of the `CONTRACT` `text`, which must be the file that `p` was built from. If the build recorded
/// no digest, it only must declare the same plan.
pub(crate) fn declaration(p: &artifacts::Published, name: &str, text: &str) -> Result<(Plan, Origins)> {
    let crate_name = &p.export.crate_name;
    let (plan, origins) = declare::parse_with_origins(text).with_context(|| format!("in {name}"))?;
    let Some(Wrapper::Contract(published)) = &p.wrapper else {
        bail!("{crate_name} was not built from a contract plan, so {name} is not its source");
    };
    ensure!(plan == *published, "{name} declares a different contract from the published {crate_name}");
    let given = sha256_hex(text.as_bytes());
    if let Some(built) = p.source_digest.as_ref().filter(|built| **built != given) {
        bail!(
            "{name} is not the file that {crate_name} was built from, so its names and positions may be wrong: \
             build.json records SHA-256 {built} for the CONTRACT it was built from, and the given file has {given}; \
             give the original file, or build again"
        );
    }
    Ok((plan, origins))
}

/// The map of a program's build into the `.barchan` files that it holds, and into `rattle` when that is given.
pub fn of_program(p: &publish::Published, rattle: Option<&Sources>, solc: &Path) -> Result<Map> {
    let map = object_map(&p.program, p.export.as_ref(), &p.name, p.object(), rattle, p.profile, solc)?;
    ensure_published(&map, &p.creation, &p.runtime)?;
    if map.immutables != p.immutables {
        let why = format!("build.json does not say where the runtime of {} holds its immutables", p.name);
        return Err(altered(&p.dir).because(why).into());
    }
    Ok(map)
}

/// The maps of the contracts that the program `p` creates, theirs included, outermost first. A creation code is data in
/// its creator's, so it is compiled on its own here. One that is not in the published code has an error instead.
pub fn of_children<'p>(
    p: &'p publish::Published,
    rattle: Option<&Sources>,
    solc: &Path,
) -> Vec<(&'p Program, Result<Map>)> {
    let mut out = vec![];
    let mut pending = vec![(&p.program, p.object().to_owned())];
    while let Some((program, object)) = pending.pop() {
        for (child, object) in program.children.iter().zip(lang_yul::child_objects(program, &object)) {
            let map = object_map(child, p.export.as_ref(), &child.name, &object, rattle, p.profile, solc);
            let published = |code: &[u8]| [&p.creation, &p.runtime].iter().any(|all| contains(all, code));
            let map = map.and_then(|m| {
                ensure!(
                    published(&m.creation.bytes),
                    "solc compiles {} to other bytes on its own than inside {}",
                    child.name,
                    p.name
                );
                Ok(m)
            });
            out.push((child, map));
            pending.push((child, object));
        }
    }
    out
}

fn object_map(
    program: &Program,
    export: Option<&Export>,
    name: &str,
    object: &str,
    rattle: Option<&Sources>,
    profile: Profile,
    solc: &Path,
) -> Result<Map> {
    let marks = Marks::default();
    let files = program.sources.files.iter().map(|f| SourceText::new(f.path.clone(), f.text.clone()));
    let mut files: Vec<SourceText> = files.collect();
    let mut items = Items::default();
    if let Some(export) = export {
        items = Items::declared(export, |f| program.items.iter().find(|i| i.name == f).map(|i| i.span));
        add_rattle(&mut items, export, rattle, &mut files);
    }
    let notes = lang_yul::Notes { marks: &marks, file: &yul_name(name), items: &items };
    let yul = lang_yul::annotated(program, export, profile, object, notes)?;
    let selector = |(_, id): (String, String)| -> Result<[u8; 4]> {
        let bytes = hex::decode(id.trim_start_matches("0x"))?;
        bytes.try_into().map_err(|_| anyhow::anyhow!("selector {id} is not four bytes"))
    };
    let selectors = publish::selectors(program).into_iter().map(selector).collect::<Result<_>>()?;
    let unplaced = items.unplaced;
    Annotated { name, object, yul, literal: None, marks, files, selectors, unplaced }.compile(profile, solc)
}

fn add_rattle(items: &mut Items, export: &Export, rattle: Option<&Sources>, files: &mut Vec<SourceText>) {
    if let Some(rattle) = rattle {
        items.locate(export, rattle, files.len());
        files.extend(rattle.files.iter().cloned());
    }
}

fn yul_name(name: &str) -> String {
    format!("{name}.yul")
}

fn contains(all: &[u8], part: &[u8]) -> bool {
    !part.is_empty() && all.windows(part.len()).any(|w| w == part)
}

fn ensure_published(map: &Map, creation: &[u8], runtime: &[u8]) -> Result<()> {
    ensure!(
        map.creation.bytes == creation && map.runtime.bytes == runtime,
        "solc's mapped bytecode for {} differs from the published bytes under the {} profile",
        map.name,
        map.profile
    );
    Ok(())
}

/// The generated `yul`, a file called `name`, with marks that map each line of its code to itself. `bodies` holds
/// functions of it, each as it is there and with its own marks, which it then gets.
fn mark_lines(name: &str, yul: &str, bodies: &[[Vec<String>; 2]], marks: &Marks) -> String {
    let mut out = String::new();
    let mut start = 0;
    let mut covered = 0;
    for line in yul.split_inclusive('\n') {
        let text = line.trim();
        let indent = line.len() - line.trim_start().len();
        if let Some([plain, marked]) = bodies.iter().find(|[plain, _]| covered == 0 && plain[0] == text) {
            marked.iter().for_each(|l| out += &format!("{:indent$}{l}\n", ""));
            covered = plain.len();
        }
        if covered > 0 {
            covered -= 1;
            start += line.len();
            continue;
        }
        if text.starts_with("object ") {
            out += &format!("{}\n", use_source(name));
        } else if !(text.is_empty() || text.starts_with("//") || text == "code {" || text == "}") {
            let at = start + indent;
            let span = Span { file: 0, start: at as u32, end: (at + text.len()) as u32 };
            out += &marks.line(Origin { role: Role::Compute, precision: Precision::Yul, span: Some(span) });
            out.push('\n');
        }
        out += line;
        start += line.len();
    }
    out
}

impl Annotated<'_> {
    fn compile(self, profile: Profile, solc: &Path) -> Result<Map> {
        let Annotated { name, object, yul, literal, marks, files, selectors, unplaced } = self;
        let mapped = solc::compile_mapped(solc, &yul_name(name), object, &yul, profile)?;
        let origins = marks.into_origins();
        let creation = Code::decode(mapped.creation, origins.len())?;
        let mut runtime = Code::decode(mapped.runtime, origins.len())?;
        runtime.settle_switch(&selectors);
        Ok(Map {
            name: name.to_owned(),
            object: object.to_owned(),
            profile,
            files,
            origins,
            yul,
            literal,
            creation,
            runtime,
            immutables: mapped.immutables,
            unplaced,
        })
    }
}

impl Map {
    pub fn origin(&self, id: usize) -> Origin {
        self.origins[id]
    }

    /// Whether `code` is this runtime with any values for its immutables.
    pub fn is_runtime(&self, code: &[u8]) -> bool {
        let own = &self.runtime.bytes;
        let mut places: Vec<usize> = self.immutables.values().flatten().copied().collect();
        places.sort_unstable();
        let starts = std::iter::once(0).chain(places.iter().map(|at| at + 32));
        let ends = places.iter().copied().chain([own.len()]);
        code.len() == own.len() && starts.zip(ends).all(|(start, end)| code[start..end] == own[start..end])
    }

    /// The source text of `span`.
    pub fn text(&self, span: Span) -> &str {
        &self.files[span.file as usize].text[span.start as usize..span.end as usize]
    }
}

const JUMPI: u8 = 0x57;

impl Code {
    /// Reads the numbers in solc's map. `origins` is how many there are.
    fn decode(mapped: MappedCode, origins: usize) -> Result<Code> {
        let MappedCode { code: bytes, source_map } = mapped;
        let mut pc = 0;
        let mut instructions = vec![];
        for entry in encode::decode(&source_map)? {
            let op = *bytes.get(pc).context("solc's map has more entries than the code has instructions")?;
            let named = entry.source == 0 && entry.length == 1;
            let origin = usize::try_from(entry.start).ok().filter(|id| named && *id < origins);
            ensure!(
                origin.is_some() || entry.source == -1,
                "solc maps the instruction at {pc} to {}:{}:{}, which no generated comment says",
                entry.start,
                entry.length,
                entry.source
            );
            instructions.push(Instruction { pc, op, origin, jump: entry.jump });
            pc += 1 + push_width(op);
        }
        Ok(Code { bytes, instructions })
    }

    /// The bytes that the instruction pushes.
    pub fn pushed(&self, i: &Instruction) -> &[u8] {
        self.bytes.get(i.pc + 1..i.pc + 1 + push_width(i.op)).unwrap_or_default()
    }

    /// Maps the selector switch's comparisons to where the switch reads the selector.
    ///
    /// solc ignores the location of a `case` and reuses the last one of the case before. The comparisons are found in
    /// the code: both profiles emit them in one straight run after the first `calldataload`, each as a conditional jump
    /// after a push of a selector. solc drops a comparison whose endpoint does what an unknown selector does, so a
    /// selector may be absent.
    fn settle_switch(&mut self, selectors: &[[u8; 4]]) {
        const CALLDATALOAD: u8 = 0x35;
        /// STOP, JUMP, JUMPDEST, RETURN, REVERT and INVALID: a straight run of code ends before or at each.
        const ENDS: [u8; 6] = [0x00, 0x56, 0x5b, 0xf3, 0xfd, 0xfe];
        // A push omits leading zeros, and selector 0 may be tested without one.
        let number = |bytes: &[u8]| {
            let zeros = bytes.iter().take_while(|b| **b == 0).count();
            bytes[zeros..].to_vec()
        };
        let selectors: Vec<Vec<u8>> = selectors.iter().map(|s| number(s)).collect();
        let (mut load, mut end, mut pushed) = (None, None, vec![]);
        for (index, i) in self.instructions.iter().enumerate().take_while(|(_, i)| !ENDS.contains(&i.op)) {
            match i.op {
                CALLDATALOAD if load.is_none() => load = Some(index),
                JUMPI if load.is_some() => {
                    if !selectors.iter().any(|id| id.is_empty() || pushed.contains(id)) {
                        break;
                    }
                    end = Some(index);
                    pushed.clear();
                }
                _ => pushed.push(number(self.pushed(i))),
            }
        }
        if let (Some(load), Some(end)) = (load, end) {
            let origin = self.instructions[load].origin;
            self.instructions[load..=end].iter_mut().for_each(|i| i.origin = origin);
        }
    }
}

fn push_width(op: u8) -> usize {
    if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_switch_is_remapped() {
        // PUSH0 CALLDATALOAD PUSH1 224 SHR, a comparison with each selector, the second without leading zeros, a revert.
        let hex = "5f3560e01c80630102030414601a57610506146020575f80fd";
        let source_map = "0:1:0:-:0;;;;5;;;;;;;;3;;7;";
        let origins = |selectors: &[[u8; 4]]| {
            let mapped = MappedCode { code: hex::decode(hex).unwrap(), source_map: source_map.to_owned() };
            let mut code = Code::decode(mapped, 8).unwrap();
            code.settle_switch(selectors);
            code.instructions.iter().map(|i| i.origin.unwrap()).collect::<Vec<_>>()
        };
        let [first, second] = [[1, 2, 3, 4], [0, 0, 5, 6]];
        assert_eq!(origins(&[first, second]), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 7]);
        // solc drops a last comparison whose endpoint only reverts, as an unknown selector does. The next jump is code of
        // an endpoint.
        assert_eq!(origins(&[first, [10, 11, 12, 13]]), [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 3, 3, 7, 7]);
        assert_eq!(origins(&[]), [0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 3, 3, 7, 7], "nothing to dispatch");
    }

    #[test]
    fn a_map_that_leads_elsewhere_is_refused() {
        let decode = |source_map: &str| {
            Code::decode(MappedCode { code: vec![0x5f, 0x5f], source_map: source_map.to_owned() }, 2)
        };
        assert!(decode("0:1:0;1").is_ok());
        assert_eq!(decode("-1:-1:-1;").unwrap().instructions[0].origin, None);
        for bad in ["2:1:0;", "0:2:0;", "0:1:1;", "0:1:0;;"] {
            assert!(decode(bad).is_err(), "{bad}");
        }
    }
}

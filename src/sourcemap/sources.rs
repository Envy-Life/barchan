//! The Rattle files behind an export: loads each crate's module tree and finds the function an export names.
//!
//! Rattle resolves names while it compiles. This repeats only as much of that as the source map needs, and
//! answers `None` for anything it is not sure of, such as a `#[path]` module or two items of one name.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};

use crate::artifacts::sha256_hex;
use crate::syntax::{self, FnItem, Item, ItemKind, Name};

/// A crate whose functions an export may hold.
#[derive(Debug, Clone)]
pub struct CrateRoot {
    pub name: String,
    /// The directory that holds the crate's `src/`.
    pub dir: PathBuf,
    /// Where `dir` is from the project's own directory, with `/` separators: empty for the project's crate,
    /// `../mathlib` for a dependency beside it. Published paths start with it, so they are never absolute.
    pub prefix: String,
}

impl CrateRoot {
    /// The project's own crate, in `dir`.
    pub fn own(name: &str, dir: &Path) -> CrateRoot {
        CrateRoot { name: name.to_owned(), dir: dir.to_owned(), prefix: String::new() }
    }
}

/// One file read for the map.
#[derive(Debug, Clone)]
pub struct SourceText {
    /// The path from the project's directory.
    pub path: String,
    pub text: String,
    pub sha256: String,
}

impl SourceText {
    pub fn new(path: String, text: String) -> SourceText {
        SourceText { sha256: sha256_hex(text.as_bytes()), path, text }
    }
}

/// Every module of the crates, and the files they came from.
#[derive(Debug, Default)]
pub struct Sources {
    pub files: Vec<SourceText>,
    modules: Vec<Module>,
}

/// A module: its path, crate name first, and its items.
#[derive(Debug)]
struct Module {
    path: Vec<String>,
    file: usize,
    items: Vec<Item>,
}

/// A function's place in the sources.
#[derive(Clone, Copy)]
pub struct Found<'s> {
    pub file: usize,
    pub item: &'s FnItem,
    module: &'s Module,
}

/// How many aliases a name may pass through, so a cycle of `use` items ends.
const ALIAS_LIMIT: usize = 16;

impl Sources {
    pub fn load(crates: &[CrateRoot]) -> Result<Sources> {
        let mut out = Sources::default();
        for c in crates {
            let src = c.dir.join("src");
            let root = ["lib.rt", "lib.rs"].into_iter().find(|n| src.join(n).is_file());
            let root = root.with_context(|| format!("{} has no lib.rt", src.display()))?;
            out.file(c, &format!("src/{root}"), "src", vec![c.name.clone()])?;
        }
        Ok(out)
    }

    /// Reads the module `path` from `rel`, a path in `c`. Its child modules are files in `children`.
    fn file(&mut self, c: &CrateRoot, rel: &str, children: &str, path: Vec<String>) -> Result<()> {
        let at = c.dir.join(rel);
        let text = fs::read_to_string(&at).with_context(|| format!("could not read {}", at.display()))?;
        let items = syntax::parse(&text);
        let shown = if c.prefix.is_empty() { rel.to_owned() } else { format!("{}/{rel}", c.prefix) };
        ensure!(!self.files.iter().any(|f| f.path == shown), "{shown} is two modules");
        self.files.push(SourceText::new(shown, text));
        self.module(c, self.files.len() - 1, children, path, items)
    }

    fn module(
        &mut self,
        c: &CrateRoot,
        file: usize,
        children: &str,
        path: Vec<String>,
        items: Vec<Item>,
    ) -> Result<()> {
        let mut before = 0;
        for item in &items {
            let attributes = self.files[file].text.get(before..item.span.start).unwrap_or_default();
            let relocated = attributes.contains("#[path");
            before = item.span.end;
            let ItemKind::Mod { name, items } = &item.kind else { continue };
            let inner = [path.as_slice(), std::slice::from_ref(&name.text)].concat();
            let dir = format!("{children}/{}", name.text);
            match items {
                _ if relocated => {}
                Some(items) => self.module(c, file, &dir, inner, items.clone())?,
                None => {
                    let candidates = [format!("{dir}.rt"), format!("{dir}.rs"), format!("{dir}/mod.rs")];
                    // A file Rattle would refuse leaves the module out, and its functions unlocated.
                    if let Some(rel) = candidates.iter().find(|r| c.dir.join(r).is_file()) {
                        self.file(c, rel, &dir, inner)?;
                    }
                }
            }
        }
        self.modules.push(Module { path, file, items });
        Ok(())
    }

    fn module_at(&self, path: &[String]) -> Option<&Module> {
        only(self.modules.iter().filter(|m| m.path == path))
    }

    /// The function an export calls `path`.
    pub fn function(&self, path: &[String]) -> Option<Found<'_>> {
        let (name, module) = path.split_last()?;
        let module = self.module_at(module)?;
        let item = only(module.items.iter().filter_map(|i| match &i.kind {
            ItemKind::Fn(f) if f.name.text == *name => Some(f),
            _ => None,
        }))?;
        Some(Found { file: module.file, item, module })
    }

    /// The item path that the callee `name` means inside `from`, if it is a function of these crates.
    pub fn resolve(&self, from: Found<'_>, name: &[Name]) -> Option<Vec<String>> {
        let segments: Vec<&str> = name.iter().map(|n| n.text.as_str()).collect();
        let path = self.absolute(from.module, &segments, ALIAS_LIMIT)?;
        self.function(&path).map(|_| path)
    }

    fn absolute(&self, module: &Module, segments: &[&str], left: usize) -> Option<Vec<String>> {
        let left = left.checked_sub(1)?;
        let (first, rest) = segments.split_first()?;
        let base = match *first {
            "crate" => vec![module.path[0].clone()],
            "self" => module.path.clone(),
            "super" => module.path.split_last().filter(|(_, up)| !up.is_empty())?.1.to_vec(),
            name => {
                let declared = module.items.iter().any(|i| match &i.kind {
                    ItemKind::Fn(f) => f.name.text == name,
                    ItemKind::Mod { name: n, .. } => n.text == name,
                    _ => false,
                });
                let mut imports = module.items.iter().filter_map(|i| match &i.kind {
                    ItemKind::Use { path, alias } if alias.text == name => Some(path),
                    _ => None,
                });
                match (declared, imports.next(), imports.next()) {
                    (true, None, _) => [module.path.as_slice(), &[name.to_owned()]].concat(),
                    (false, Some(path), None) => {
                        let path: Vec<&str> = path.iter().map(|n| n.text.as_str()).collect();
                        // `use math::f` starts at a crate, or at a module beside the import.
                        if path == [name] { vec![name.to_owned()] } else { self.absolute(module, &path, left)? }
                    }
                    (false, None, _) if self.module_at(&[name.to_owned()]).is_some() => vec![name.to_owned()],
                    _ => return None,
                }
            }
        };
        let mut at = base;
        for (i, segment) in rest.iter().enumerate() {
            // A re-export in a module on the way continues from that module.
            if let Some(m) = self.module_at(&at)
                && *segment != "super"
            {
                return self.absolute(m, &rest[i..], left);
            }
            match *segment {
                "super" => {
                    at.pop();
                }
                name => at.push(name.to_owned()),
            }
        }
        (!at.is_empty()).then_some(at)
    }
}

/// The one element of `it`, or `None` if there are none or several.
fn only<T>(mut it: impl Iterator<Item = T>) -> Option<T> {
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(files: &[(&str, &str)]) -> (tempfile::TempDir, Sources) {
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let at = dir.path().join(path);
            fs::create_dir_all(at.parent().unwrap()).unwrap();
            fs::write(at, text).unwrap();
        }
        let sources = Sources::load(&[
            CrateRoot::own("app", &dir.path().join("app")),
            CrateRoot { name: "mathlib".into(), dir: dir.path().join("mathlib"), prefix: "../mathlib".into() },
        ])
        .unwrap();
        (dir, sources)
    }

    const LIB: (&str, &str) = ("mathlib/src/lib.rt", "pub fn scale(a: u128) -> u128 { a }\n");

    fn path(text: &str) -> Vec<String> {
        text.split("::").map(str::to_owned).collect()
    }

    fn name(text: &str) -> Vec<Name> {
        path(text).into_iter().map(|text| Name { text, span: syntax::Span::new(0, 0) }).collect()
    }

    #[test]
    fn modules_and_dependencies_are_found_in_their_files() {
        let (_dir, s) = project(&[
            LIB,
            (
                "app/src/lib.rt",
                "mod foo;\nmod inner { pub fn f() -> u8 { 1 } }\nuse foo::deep as d;\nuse mathlib::scale;\n\
                 use foo::bar::again;\nfn top() -> u8 { 1 }\n",
            ),
            ("app/src/foo.rt", "pub mod bar;\npub fn deep() -> u8 { 1 }\n"),
            ("app/src/foo/bar.rt", "pub use super::deep as again;\npub fn leaf() -> u8 { 1 }\n"),
        ]);
        let file = |p: &str| s.function(&path(p)).map(|f| s.files[f.file].path.as_str());
        assert_eq!(file("app::top"), Some("src/lib.rt"));
        assert_eq!(file("app::inner::f"), Some("src/lib.rt"));
        assert_eq!(file("app::foo::deep"), Some("src/foo.rt"));
        assert_eq!(file("app::foo::bar::leaf"), Some("src/foo/bar.rt"));
        assert_eq!(file("mathlib::scale"), Some("../mathlib/src/lib.rt"));
        assert_eq!(file("app::missing"), None);

        let top = s.function(&path("app::top")).unwrap();
        let from_top = |n: &str| s.resolve(top, &name(n)).map(|p| p.join("::"));
        for (written, means) in [
            ("top", "app::top"),
            ("d", "app::foo::deep"),
            ("scale", "mathlib::scale"),
            ("mathlib::scale", "mathlib::scale"),
            ("again", "app::foo::deep"),
            ("foo::bar::leaf", "app::foo::bar::leaf"),
            ("crate::inner::f", "app::inner::f"),
            ("self::foo::deep", "app::foo::deep"),
        ] {
            assert_eq!(from_top(written).as_deref(), Some(means), "{written}");
        }
        for unknown in ["leaf", "u128::pow", "foo::absent", "super::top"] {
            assert_eq!(from_top(unknown), None, "{unknown}");
        }
        let leaf = s.function(&path("app::foo::bar::leaf")).unwrap();
        assert_eq!(s.resolve(leaf, &name("super::super::top")), Some(path("app::top")));
    }

    /// Where Rattle's choice is not certain here, there is no answer.
    #[test]
    fn uncertain_items_have_no_place() {
        let (_dir, s) = project(&[
            LIB,
            (
                "app/src/lib.rt",
                "#[path = \"other.rt\"]\nmod foo;\nfn twice() -> u8 { 1 }\nfn twice() -> u8 { 2 }\n\
                 use a as b;\nuse b as a;\nfn top() -> u8 { 1 }\n",
            ),
            ("app/src/foo.rt", "pub fn f() -> u8 { 1 }\n"),
        ]);
        assert!(s.function(&path("app::foo::f")).is_none());
        assert!(s.function(&path("app::twice")).is_none());
        let top = s.function(&path("app::top")).unwrap();
        assert_eq!(s.resolve(top, &name("a")), None);
    }
}

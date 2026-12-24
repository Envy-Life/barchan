//! Reads a program's root file and everything it imports.
//!
//! An import is resolved on paths alone, relative to the importing file's displayed path. So the saved texts and paths
//! are enough to load the same program again.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::{fs, io, str};

use anyhow::{Context, Error, Result, bail, ensure};

use super::ast::{File, Import};
use super::source::{Diag, SourceFile, Sources, Span};
use super::{on_deep_stack, syntax};

pub(crate) const EXTENSION: &str = ".barchan";

/// A program's parsed files.
#[derive(Debug, Clone)]
pub struct Loaded {
    pub sources: Sources,
    /// One per source file, in the same order.
    pub files: Vec<File>,
    /// For each file, the file index that each of its `imports` resolves to.
    pub imports: Vec<Vec<usize>>,
}

/// Loads the program whose root file is `root`.
pub fn load(root: &Path) -> Result<Loaded> {
    let name = root.file_name().with_context(|| format!("{} does not name a file", root.display()))?;
    let name = name.to_str().with_context(|| format!("the file name of {} is not UTF-8", root.display()))?;
    ensure!(name.ends_with(EXTENSION), "{} does not end in `{EXTENSION}`", root.display());
    let directory = root.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let read = || -> io::Result<(Disk, Vec<u8>)> {
        let mut disk = Disk { root: directory.canonicalize()? };
        let file = disk.find(name)?;
        let bytes = disk.read(&file)?;
        Ok((disk, bytes))
    };
    let (disk, bytes) = read().with_context(|| format!("cannot read {}", root.display()))?;
    Loader::new(disk).run(name.to_string(), bytes)
}

/// Loads a program from saved sources, whose first file is the root. An import of a file that is not among them is
/// an error, and so is a file that nothing imports.
///
/// The result lists the files in first-import order, which is the order that `load` saves.
pub fn from_sources(sources: Sources) -> Result<Loaded> {
    let mut saved = Saved { files: HashMap::new(), aliases: HashMap::new() };
    let paths: Vec<String> = sources.files.iter().map(|file| file.path.clone()).collect();
    let root = paths.first().context("the saved sources hold no file")?.clone();
    ensure!(!root.contains('/'), "the saved root file `{root}` is not in the root directory");
    for SourceFile { path, text } in sources.files {
        check_saved_path(&path)?;
        ensure!(saved.files.insert(path.clone(), text).is_none(), "the saved sources hold `{path}` twice");
    }
    for (alias, path) in sources.aliases {
        check_saved_path(&alias)?;
        ensure!(saved.files.contains_key(&path), "the saved alias `{alias}` names `{path}`, which is not saved");
        ensure!(!saved.files.contains_key(&alias), "`{alias}` is both a saved file and an alias");
        ensure!(
            saved.aliases.insert(alias.clone(), path).is_none(),
            "the saved sources hold the alias `{alias}` twice"
        );
    }
    let bytes = saved.read(&root).expect("the root file is saved");
    let loaded = Loader::new(saved).run(root, bytes)?;
    let used: HashSet<&str> = loaded.sources.files.iter().map(|file| file.path.as_str()).collect();
    let unused: Vec<String> =
        paths.iter().filter(|path| !used.contains(path.as_str())).map(|path| format!("`{path}`")).collect();
    ensure!(unused.is_empty(), "no file imports the saved {}", unused.join(", "));
    Ok(loaded)
}

fn check_saved_path(path: &str) -> Result<()> {
    if let Err(reason) = check_import_path(path) {
        bail!("the saved path `{path}` is invalid: {reason}");
    }
    ensure!(resolve("", path) == path, "the saved path `{path}` is not normalized");
    Ok(())
}

/// Where a program's files are.
pub(super) trait Store: Send {
    /// The one path that identifies the file at `path`. Both are relative to the root directory. They differ only
    /// when `path` leaves that directory and enters it again by name.
    fn find(&self, path: &str) -> io::Result<String>;

    /// Reads a file by the path that `find` returned.
    fn read(&mut self, file: &str) -> io::Result<Vec<u8>>;
}

pub(super) struct Disk {
    /// The canonical path of the root directory.
    pub(super) root: PathBuf,
}

impl Store for Disk {
    /// Refuses a symbolic link. A linked file's own imports would depend on which of its paths came first.
    fn find(&self, path: &str) -> io::Result<String> {
        let mut named = self.root.clone();
        for part in path.split('/') {
            match part {
                ".." => drop(named.pop()),
                part => named.push(part),
            }
        }
        let file = named.canonicalize()?;
        let own = relative(&self.root, &file);
        if file != named {
            return Err(io::Error::other(format!(
                "a symbolic link leads to `{own}`; import that file by its own path"
            )));
        }
        Ok(own)
    }

    fn read(&mut self, file: &str) -> io::Result<Vec<u8>> {
        fs::read(self.root.join(file))
    }
}

struct Saved {
    files: HashMap<String, String>,
    aliases: HashMap<String, String>,
}

impl Store for Saved {
    fn find(&self, path: &str) -> io::Result<String> {
        let path = self.aliases.get(path).map_or(path, String::as_str);
        match self.files.contains_key(path) {
            true => Ok(path.to_string()),
            false => Err(io::Error::new(io::ErrorKind::NotFound, "it is not among the saved sources")),
        }
    }

    fn read(&mut self, file: &str) -> io::Result<Vec<u8>> {
        // Each file is read once.
        self.files.get_mut(file).map(|text| std::mem::take(text).into_bytes()).ok_or(io::ErrorKind::NotFound.into())
    }
}

/// What a load that goes on after an error leaves out.
#[derive(Default)]
pub(super) struct Recovery {
    pub errors: Vec<Diag>,
    /// The text that could not be parsed.
    pub skipped: Vec<Span>,
    /// The imports that lead to no file.
    pub imports: Vec<Import>,
}

pub(super) struct Loader<S: Store> {
    store: S,
    /// `None` stops at the first error.
    recovery: Option<Recovery>,
    /// The index of each loaded file, by its path.
    indexes: HashMap<String, usize>,
    loaded: Loaded,
}

impl<S: Store> Loader<S> {
    pub(super) fn new(store: S) -> Loader<S> {
        let loaded = Loaded { sources: Sources::default(), files: vec![], imports: vec![] };
        Loader { store, recovery: None, indexes: HashMap::new(), loaded }
    }

    /// Loads what it can of an unfinished program.
    pub(super) fn recover(mut self, path: String, bytes: Vec<u8>) -> Result<(Loaded, Recovery)> {
        self.recovery = Some(Recovery::default());
        let result = on_deep_stack(|| self.add(path, bytes).and_then(|()| self.follow())).map_err(Error::msg)?;
        result.expect("a recovering load keeps its errors");
        Ok((self.loaded, self.recovery.expect("it was just set")))
    }

    /// Leaves out import `i` of file `importer` and keeps the error, or fails with it.
    fn skip_import(&mut self, importer: usize, i: usize, diag: Diag) -> Result<(), Diag> {
        let Some(recovery) = &mut self.recovery else { return Err(diag) };
        recovery.errors.push(diag);
        recovery.imports.push(self.loaded.files[importer].imports.remove(i));
        Ok(())
    }

    /// Loads the root file and, depth first, everything it reaches.
    fn run(mut self, path: String, bytes: Vec<u8>) -> Result<Loaded> {
        let result = on_deep_stack(|| self.add(path, bytes).and_then(|()| self.follow())).map_err(Error::msg)?;
        match result {
            Ok(()) => Ok(self.loaded),
            Err(diag) => Err(self.loaded.sources.error(diag).into()),
        }
    }

    /// Parses a new file and gives it the next index.
    fn add(&mut self, path: String, bytes: Vec<u8>) -> Result<(), Diag> {
        let index = self.loaded.files.len();
        // Keep the text before the first bad byte, so that the error can point there.
        let (text, valid) = match String::from_utf8(bytes) {
            Ok(text) => (text, true),
            Err(error) => {
                let end = error.utf8_error().valid_up_to();
                (String::from_utf8_lossy(&error.as_bytes()[..end]).into_owned(), false)
            }
        };
        let end = text.len() as u32;
        self.loaded.sources.files.push(SourceFile { path: path.clone(), text });
        let file = index as u32;
        let text = &self.loaded.sources.files[index].text;
        let parsed = if !valid {
            let diag = Diag::new(Span { file, start: end, end }, "the file is not UTF-8 from here on");
            let Some(recovery) = &mut self.recovery else { return Err(diag) };
            recovery.errors.push(diag);
            recovery.skipped.push(Span { file, start: 0, end });
            File::default()
        } else if let Some(recovery) = &mut self.recovery {
            let (parsed, error, skipped) = syntax::recover(file, text);
            recovery.errors.extend(error);
            recovery.skipped.extend(skipped);
            parsed
        } else {
            syntax::parse(file, text)?
        };
        self.loaded.files.push(parsed);
        self.loaded.imports.push(vec![]);
        self.indexes.insert(path, index);
        Ok(())
    }

    fn follow(&mut self) -> Result<(), Diag> {
        // An explicit stack: a long import chain must not overflow the thread's. The last resolved import of each open
        // file leads to the next one.
        let mut open = vec![0];
        while let Some(&importer) = open.last() {
            let resolved = self.loaded.imports[importer].len();
            let Some(import) = self.loaded.files[importer].imports.get(resolved) else {
                open.pop();
                continue;
            };
            let (span, written) = (import.path_span, import.path.clone());
            let (target, is_new) = match self.import(importer, span, &written) {
                Ok(found) => found,
                Err(diag) => {
                    self.skip_import(importer, resolved, diag)?;
                    continue;
                }
            };
            self.loaded.imports[importer].push(target);
            if is_new {
                open.push(target);
            } else if let Some(first) = open.iter().position(|file| *file == target) {
                let diag = self.cycle(&open[first..], span);
                self.skip_import(importer, resolved, diag)?;
                self.loaded.imports[importer].pop();
            }
        }
        Ok(())
    }

    /// The index of the file that `importer` imports as `written`, and whether this is its first import.
    fn import(&mut self, importer: usize, span: Span, written: &str) -> Result<(usize, bool), Diag> {
        check_import_path(written).map_err(|reason| Diag::new(span, reason))?;
        let path = resolve(&self.loaded.sources.files[importer].path, written);
        let unreadable = |error: io::Error| Diag::new(span, format!("cannot read `{path}`: {error}"));
        let file = self.store.find(&path).map_err(unreadable)?;
        let aliases = &mut self.loaded.sources.aliases;
        // Without the disk, nothing else says that the two paths are one file.
        if file != path && !aliases.iter().any(|(alias, _)| *alias == path) {
            aliases.push((path.clone(), file.clone()));
        }
        if let Some(&index) = self.indexes.get(&file) {
            return Ok((index, false));
        }
        let bytes = self.store.read(&file).map_err(unreadable)?;
        self.add(file, bytes)?;
        Ok((self.loaded.files.len() - 1, true))
    }

    /// The error for the import at `closing`, which leads from the last file of `chain` back to its first.
    fn cycle(&self, chain: &[usize], closing: Span) -> Diag {
        let path = |file: usize| self.loaded.sources.files[file].path.as_str();
        let first = path(chain[0]);
        let names: Vec<String> = chain.iter().map(|file| format!("`{}`", path(*file))).collect();
        let mut diag = Diag::new(closing, format!("import cycle: {} -> `{first}`", names.join(" -> ")));
        for pair in chain.windows(2) {
            let (from, to) = (pair[0], pair[1]);
            let import = &self.loaded.files[from].imports[self.loaded.imports[from].len() - 1];
            diag = diag.note(import.path_span, format!("`{}` imports `{}`", path(from), path(to)));
        }
        diag
    }
}

/// Checks the spelling of an import path. The error says what is wrong with it.
pub(crate) fn check_import_path(path: &str) -> Result<(), String> {
    // A drive letter makes a path absolute on Windows. Refuse it everywhere, so a program means the same everywhere.
    let has_drive = path.as_bytes().get(1) == Some(&b':');
    if path.starts_with('/') || has_drive {
        return Err(format!("`{path}` is absolute; an import path is relative to the importing file"));
    }
    if path.contains('\\') {
        return Err("an import path separates directories with `/`".to_string());
    }
    if !path.ends_with(EXTENSION) {
        return Err(format!("`{path}` does not end in `{EXTENSION}`"));
    }
    Ok(())
}

/// The path of `import` in the file `importer`, relative to the root directory and without `.` or inner `..`.
pub(crate) fn resolve(importer: &str, import: &str) -> String {
    let directory = importer.rsplit_once('/').map_or("", |(directory, _)| directory);
    let mut parts: Vec<&str> = vec![];
    for part in directory.split('/').chain(import.split('/')) {
        match part {
            "" | "." => {}
            ".." if parts.last().is_some_and(|last| *last != "..") => {
                parts.pop();
            }
            _ => parts.push(part),
        }
    }
    parts.join("/")
}

/// The path from the directory `from` to `to`. Both are canonical.
pub(crate) fn relative(from: &Path, to: &Path) -> String {
    let common = from.components().zip(to.components()).take_while(|(a, b)| a == b).count();
    let up = from.components().skip(common).map(|_| "..".to_owned());
    let down = to.components().skip(common).map(|c| c.as_os_str().to_string_lossy().into_owned());
    up.chain(down).collect::<Vec<_>>().join("/")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::source::LangError;

    /// A directory with `files`, whose root file is `app/contract.barchan`.
    fn project(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        dir
    }

    fn load_root(dir: &tempfile::TempDir) -> Result<Loaded> {
        load(&dir.path().join("app/contract.barchan"))
    }

    fn lang_error(result: Result<Loaded>) -> String {
        result.unwrap_err().downcast_ref::<LangError>().expect("the error has a position").to_string()
    }

    fn paths(loaded: &Loaded) -> Vec<&str> {
        loaded.sources.files.iter().map(|file| file.path.as_str()).collect()
    }

    fn sources(files: &[(&str, &str)]) -> Sources {
        let files = files.iter().map(|(path, text)| SourceFile { path: path.to_string(), text: text.to_string() });
        Sources { files: files.collect(), aliases: vec![] }
    }

    /// Loads the program from its saved sources and checks that nothing changed.
    fn assert_rebuilds(loaded: &Loaded) {
        let again = from_sources(loaded.sources.clone()).unwrap();
        assert_eq!(again.sources, loaded.sources);
        assert_eq!(again.imports, loaded.imports);
        assert_eq!(format!("{:?}", again.files), format!("{:?}", loaded.files));
    }

    #[test]
    fn loads_a_diamond_once_in_first_import_order() {
        let dir = project(&[
            (
                "app/contract.barchan",
                "import { A } from \"./a.barchan\"; import { B } from \"../lib/b.barchan\"; contract C is A, B { }",
            ),
            ("app/a.barchan", "import { D } from \"../lib/x/../d.barchan\"; abstract contract A is D { }"),
            ("lib/b.barchan", "import { D } from \"d.barchan\"; abstract contract B is D { }"),
            ("lib/d.barchan", "abstract contract D { }"),
        ]);
        let loaded = load_root(&dir).unwrap();
        assert_eq!(paths(&loaded), ["contract.barchan", "a.barchan", "../lib/d.barchan", "../lib/b.barchan"]);
        assert_eq!(loaded.imports, [vec![1, 3], vec![2], vec![], vec![2]]);
        assert_eq!(loaded.files.len(), 4);
        assert!(loaded.sources.aliases.is_empty());
        assert_rebuilds(&loaded);
    }

    #[test]
    fn a_path_that_enters_the_root_directory_again_names_the_same_file() {
        let (own, again) = ("import { A } from \"a.barchan\";", "import { A as B } from \"../app/a.barchan\";");
        for root in [format!("{own}{again}"), format!("{again}{own}")] {
            let dir = project(&[
                ("app/contract.barchan", &root),
                ("app/a.barchan", "import { C } from \"c.barchan\";"),
                ("app/c.barchan", ""),
            ]);
            let loaded = load_root(&dir).unwrap();
            assert_eq!(paths(&loaded), ["contract.barchan", "a.barchan", "c.barchan"]);
            assert_eq!(loaded.imports[0], [1, 1]);
            assert_eq!(loaded.sources.aliases, [("../app/a.barchan".to_string(), "a.barchan".to_string())]);
            assert_rebuilds(&loaded);
        }
    }

    #[cfg(unix)]
    #[test]
    fn an_import_through_a_symbolic_link_is_an_error() {
        use std::os::unix::fs::symlink;
        // `one/a.barchan` is a link, and each directory has its own `b.barchan`. Whichever path came first would
        // otherwise decide which of them `a.barchan` imports.
        let (one, two) = ("import { A } from \"../one/a.barchan\";", "import { A as B } from \"../two/a.barchan\";");
        for (root, column) in [(format!("{one}{two}"), 19), (format!("{two}{one}"), 61)] {
            let dir = project(&[
                ("app/contract.barchan", &root),
                ("one/b.barchan", ""),
                ("two/a.barchan", "import { B } from \"b.barchan\";"),
                ("two/b.barchan", ""),
            ]);
            symlink("../two/a.barchan", dir.path().join("one/a.barchan")).unwrap();
            let expected = format!(
                "contract.barchan:1:{column}: cannot read `../one/a.barchan`: a symbolic link leads to \
                 `../two/a.barchan`; import that file by its own path"
            );
            assert_eq!(lang_error(load_root(&dir)), expected);
        }
        // A linked directory on the way is as ambiguous as a linked file.
        let dir =
            project(&[("app/contract.barchan", "import { A } from \"lib/a.barchan\";"), ("shared/a.barchan", "")]);
        symlink("../shared", dir.path().join("app/lib")).unwrap();
        assert!(lang_error(load_root(&dir)).contains("leads to `../shared/a.barchan`"));
        // The project itself may be reached through one.
        fs::write(dir.path().join("app/contract.barchan"), "import { A } from \"../shared/a.barchan\";").unwrap();
        symlink("app", dir.path().join("link")).unwrap();
        let loaded = load(&dir.path().join("link/contract.barchan")).unwrap();
        assert_eq!(paths(&loaded), ["contract.barchan", "../shared/a.barchan"]);
        // The root file may not be one.
        symlink("contract.barchan", dir.path().join("app/other.barchan")).unwrap();
        let error = format!("{:#}", load(&dir.path().join("app/other.barchan")).unwrap_err());
        assert!(error.contains("a symbolic link leads to `contract.barchan`"), "{error}");
    }

    #[test]
    fn relative_paths_cross_directories() {
        assert_eq!(relative(Path::new("/m/examples/a"), Path::new("/m/examples/lib/src/lib.rt")), "../lib/src/lib.rt");
        assert_eq!(relative(Path::new("/m/a"), Path::new("/m/a/src/lib.rt")), "src/lib.rt");
        assert_eq!(resolve("contract.barchan", "../a/./b/../c.barchan"), "../a/c.barchan");
        assert_eq!(resolve("a/b.barchan", "../../c.barchan"), "../c.barchan");
    }

    #[test]
    fn a_cycle_names_its_chain() {
        let files = [
            ("contract.barchan", "import { A } from \"a.barchan\";"),
            ("a.barchan", "// é\r\n/* é */ import { B } from \"lib/b.barchan\";"),
            ("lib/b.barchan", "import { C } from \"c.barchan\";"),
            ("lib/c.barchan", "\nimport { A } from \"../a.barchan\";"),
        ];
        // The root is not part of the cycle, so the chain leaves it out.
        let expected = "lib/c.barchan:2:19: import cycle: `a.barchan` -> `lib/b.barchan` -> `lib/c.barchan` -> \
                        `a.barchan`\n  \
                        a.barchan:2:27: `a.barchan` imports `lib/b.barchan`\n  \
                        lib/b.barchan:1:19: `lib/b.barchan` imports `lib/c.barchan`";
        assert_eq!(lang_error(from_sources(sources(&files))), expected);
        let on_disk: Vec<(String, &str)> = files.iter().map(|(path, text)| (format!("app/{path}"), *text)).collect();
        let on_disk: Vec<(&str, &str)> = on_disk.iter().map(|(path, text)| (path.as_str(), *text)).collect();
        assert_eq!(lang_error(load_root(&project(&on_disk))), expected);

        let own = sources(&[("contract.barchan", "import { A } from \"x/../contract.barchan\";")]);
        assert_eq!(
            lang_error(from_sources(own)),
            "contract.barchan:1:19: import cycle: `contract.barchan` -> `contract.barchan`"
        );
    }

    #[test]
    fn a_bad_import_is_an_error_at_its_path() {
        for (path, message) in [
            ("gone.barchan", "cannot read `gone.barchan`: No such file or directory (os error 2)"),
            (
                "../../no-such-barchan-dir/gone.barchan",
                "cannot read `../../no-such-barchan-dir/gone.barchan`: No such file or directory (os error 2)",
            ),
            ("a.sol", "`a.sol` does not end in `.barchan`"),
            ("", "`` does not end in `.barchan`"),
            ("/a.barchan", "`/a.barchan` is absolute; an import path is relative to the importing file"),
            ("C:/a.barchan", "`C:/a.barchan` is absolute; an import path is relative to the importing file"),
            ("..\\a.barchan", "an import path separates directories with `/`"),
        ] {
            let dir = project(&[("app/contract.barchan", &format!("import {{ A }} from \"{path}\";"))]);
            assert_eq!(lang_error(load_root(&dir)), format!("contract.barchan:1:19: {message}"), "{path}");
        }
    }

    #[test]
    fn errors_inside_a_file_point_into_it() {
        let dir = project(&[
            ("app/contract.barchan", "import { A } from \"../lib/a.barchan\";"),
            ("lib/a.barchan", "// é\n fn 1"),
        ]);
        assert_eq!(lang_error(load_root(&dir)), "../lib/a.barchan:2:5: expected a function's name, found `1`");
        fs::write(dir.path().join("lib/a.barchan"), b"// \xc3\xa9\n// \xc3\xa9\xff").unwrap();
        assert_eq!(lang_error(load_root(&dir)), "../lib/a.barchan:2:5: the file is not UTF-8 from here on");
    }

    #[test]
    fn the_root_file_must_exist_and_have_the_extension() {
        let dir = project(&[("app/contract.sol", "")]);
        let error = format!("{:#}", load_root(&dir).unwrap_err());
        assert!(error.contains("cannot read") && error.contains("app/contract.barchan"), "{error}");
        let error = load(&dir.path().join("app/contract.sol")).unwrap_err().to_string();
        assert!(error.ends_with("does not end in `.barchan`"), "{error}");
    }

    #[test]
    fn saved_sources_must_be_exactly_the_program() {
        let import_a = ("contract.barchan", "import { A } from \"a.barchan\";");
        let a = ("a.barchan", "");
        assert!(from_sources(sources(&[import_a, a])).is_ok());
        for (files, message) in [
            (vec![], "the saved sources hold no file"),
            (vec![import_a], "contract.barchan:1:19: cannot read `a.barchan`: it is not among the saved sources"),
            (vec![import_a, a, ("b.barchan", "")], "no file imports the saved `b.barchan`"),
            (vec![import_a, a, a], "the saved sources hold `a.barchan` twice"),
            (vec![import_a, ("x/../a.barchan", "")], "the saved path `x/../a.barchan` is not normalized"),
            (
                vec![("app/contract.barchan", "")],
                "the saved root file `app/contract.barchan` is not in the root directory",
            ),
            (
                vec![("contract.sol", "")],
                "the saved path `contract.sol` is invalid: `contract.sol` does not end in `.barchan`",
            ),
        ] {
            assert_eq!(from_sources(sources(&files)).unwrap_err().to_string(), message);
        }
        let mut stale = sources(&[import_a, a]);
        stale.aliases.push(("b.barchan".into(), "c.barchan".into()));
        assert!(from_sources(stale).unwrap_err().to_string().contains("names `c.barchan`, which is not saved"));
    }

    #[test]
    fn saved_order_does_not_matter_after_the_root() {
        let root = ("contract.barchan", "import { B } from \"b.barchan\"; import { A } from \"a.barchan\";");
        let loaded = from_sources(sources(&[root, ("a.barchan", ""), ("b.barchan", "")])).unwrap();
        assert_eq!(paths(&loaded), ["contract.barchan", "b.barchan", "a.barchan"]);
        assert_eq!(loaded.imports[0], [1, 2]);
    }

    #[test]
    fn a_long_import_chain_does_not_overflow_the_stack() {
        let last = 20_000;
        let mut files = vec![("contract.barchan".to_string(), "import { A } from \"0.barchan\";".to_string())];
        for i in 0..last {
            files.push((format!("{i}.barchan"), format!("import {{ A }} from \"{}.barchan\";", i + 1)));
        }
        files.push((format!("{last}.barchan"), String::new()));
        let files = files.into_iter().map(|(path, text)| SourceFile { path, text }).collect();
        assert_eq!(from_sources(Sources { files, aliases: vec![] }).unwrap().files.len(), last + 2);
    }

    /// The parser and the checker must not rely on their caller's stack: a test's thread has 2 MiB, and an unoptimized
    /// parser needs more for a program at the limit.
    #[test]
    fn the_deepest_program_needs_no_stack_of_its_caller() {
        let deep = |open: &str, close: &str| {
            let value = format!("{}a{}", open.repeat(120), close.repeat(120));
            let text = format!("contract C {{ fn f(a: bool) external pure -> bool {{ return {value}; }} }}");
            Sources { files: vec![SourceFile { path: "contract.barchan".to_owned(), text }], aliases: vec![] }
        };
        let read = move || {
            for (open, close) in [("(", ")"), ("!", ""), ("a ? a : ", "")] {
                let loaded = from_sources(deep(open, close)).unwrap();
                crate::lang::check::check(&loaded).unwrap();
            }
        };
        std::thread::Builder::new().stack_size(512 << 10).spawn(read).unwrap().join().unwrap();
    }
}

//! `barchan fmt` (RFC 0031): lays out Rattle source with Rattle's own formatter, and `.barchan` and `CONTRACT` files
//! with ours.
//!
//! No result is trusted. A `.rt` or `.barchan` file is replaced only if every token and comment survived, and a
//! `CONTRACT` only if it also still declares the same plan. A file that does not parse is never written.

use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::declare;
use crate::inputs::is_ignored_entry;
use crate::lang;
use crate::syntax::{LineIndex, lex_with_comments};
use crate::tools::formatter;

/// A layout that would change what a file says. The file it came from is never replaced with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayoutChanged(pub String);

impl fmt::Display for LayoutChanged {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}; the file is unchanged (this is a formatter bug)", self.0)
    }
}

impl std::error::Error for LayoutChanged {}

/// The source languages that `fmt` lays out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Language {
    Rattle,
    Contract,
    /// A `.barchan` file.
    Program,
}

impl Language {
    /// The language of the file at `path`, by its name.
    pub fn of(path: &Path) -> Option<Self> {
        if path.extension() == Some(OsStr::new("rt")) {
            Some(Language::Rattle)
        } else if path.extension() == Some(OsStr::new("barchan")) {
            Some(Language::Program)
        } else if path.file_name() == Some(OsStr::new(declare::FILE)) {
            Some(Language::Contract)
        } else {
            None
        }
    }
}

/// Returns `text` laid out, or an error if it does not parse or its layout would change more than layout.
/// `program` is Rattle's formatter, which only `Language::Rattle` runs.
pub fn format(language: Language, text: &str, program: &Path) -> Result<String> {
    match language {
        Language::Contract => declare::format(text),
        Language::Program => lang::format(text),
        Language::Rattle => {
            let out = formatter::run(program, text)?;
            same_program(text, &out)?;
            Ok(out)
        }
    }
}

/// What happened to one file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Unchanged,
    /// The file was rewritten, or would be under `check`.
    Changed,
}

/// Formats the file at `path` in place, or only reports whether it would change.
pub fn format_file(path: &Path, check: bool, program: &Path) -> Result<Outcome> {
    let language = Language::of(path)
        .with_context(|| format!("{} is not a .rt, .barchan or {} file", path.display(), declare::FILE))?;
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    let out = format(language, &text, program).with_context(|| path.display().to_string())?;
    if out == text {
        return Ok(Outcome::Unchanged);
    }
    if !check {
        replace(path, &text, &out)?;
    }
    Ok(Outcome::Changed)
}

/// Replaces the file's `before` with `after` in one step, so no reader sees half a file. A symbolic link keeps
/// pointing at the file that is replaced. A file that may not be written is refused, and so is one with several hard
/// links, since its other names would keep the old text.
fn replace(path: &Path, before: &str, after: &str) -> Result<()> {
    let target = path.canonicalize().with_context(|| format!("could not resolve {}", path.display()))?;
    let name = target.file_name().with_context(|| format!("{} has no name", target.display()))?;
    let staged = target.with_file_name(format!(".{}.fmt-{}", name.to_string_lossy(), std::process::id()));
    let publish = || -> Result<()> {
        let links = fs::OpenOptions::new().write(true).open(&target)?.metadata()?.nlink();
        if links > 1 {
            let why = format!("it has {links} hard links, and its other names would keep the old text");
            return Err(io::Error::other(why).into());
        }
        fs::write(&staged, after)?;
        fs::set_permissions(&staged, fs::metadata(&target)?.permissions())?;
        if fs::read(&target)? != before.as_bytes() {
            return Err(io::Error::other("it changed while it was formatted; run it again").into());
        }
        fs::rename(&staged, &target)?;
        Ok(())
    };
    publish().inspect_err(|_| drop(fs::remove_file(&staged))).with_context(|| format!("{}", path.display()))
}

/// The files to format: each named file, and every `.rt`, `.barchan` and `CONTRACT` file below each named directory. Skips
/// hidden entries, editor backups, symbolic links and the generated `out` and `target` directories.
pub fn collect(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
        for entry in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
            let entry = entry?;
            let (name, kind) = (entry.file_name(), entry.file_type()?);
            if is_ignored_entry(&name) {
                continue;
            }
            if kind.is_dir() && name != "out" && name != "target" {
                walk(&entry.path(), out)?;
            } else if kind.is_file() && Language::of(&entry.path()).is_some() {
                out.push(entry.path());
            }
        }
        Ok(())
    }
    let mut out = vec![];
    for path in paths {
        if path.is_dir() { walk(path, &mut out)? } else { out.push(path.clone()) }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Fails unless `after` holds the tokens and comments of `before`, in order. A formatter may only change the space
/// between them and add or drop the comma that ends a list. The text of a clause or of a `name! { ... }` is AnTT or
/// a macro's own language, where a line's indentation can matter, so it must survive byte for byte.
pub fn same_program(before: &str, after: &str) -> Result<()> {
    let (was, is) = (significant(before), significant(after));
    let differs = was.iter().zip(&is).position(|((_, a), (_, b))| a != b);
    let at = match differs {
        Some(i) => i,
        None if was.len() == is.len() => return Ok(()),
        None => was.len().min(is.len()),
    };
    let show =
        |list: &[(usize, &str)]| list.get(at).map_or("the end of the file".to_owned(), |(_, t)| format!("`{t}`"));
    let offset = was.get(at).map_or(before.len(), |(offset, _)| *offset);
    let (line, column) = LineIndex::new(before).line_column(offset);
    Err(LayoutChanged(format!("{line}:{column}: the formatter changed {} to {}", show(&was), show(&is))).into())
}

/// The parts of a file that formatting must keep, each with its offset.
fn significant(text: &str) -> Vec<(usize, &str)> {
    let pieces: Vec<_> = lex_with_comments(text).into_iter().map(|s| (s, s.text(text))).collect();
    let mut out: Vec<(usize, &str)> = vec![];
    // The open brackets: where each stands in `out`, and how many commas it holds.
    let mut open: Vec<(usize, usize)> = vec![];
    // Inside a `where` clause, how many brackets were open at its start. Its list ends at the body, a clause or `;`.
    let mut bounds = None;
    let mut i = 0;
    while i < pieces.len() {
        let (span, word) = pieces[i];
        let after_comma = out.last().is_some_and(|(_, w)| *w == ",");
        // The `;` of an array type is inside brackets that opened after `where`.
        let ends_bounds = bounds.is_some_and(|depth| {
            open.len() == depth && matches!(word, "{" | ";" | "requires" | "ensures" | "decreases")
        });
        if after_comma && (word.starts_with('>') || ends_bounds) {
            out.pop();
        }
        if word == "where" {
            bounds = Some(open.len());
        } else if ends_bounds {
            bounds = None;
        }
        match word {
            "(" | "[" | "{" => open.push((out.len(), 0)),
            "," => {
                if let Some((_, commas)) = open.last_mut() {
                    *commas += 1;
                }
            }
            ")" | "]" | "}" => {
                let (bracket, commas) = open.pop().unwrap_or((0, 0));
                // `(x,)` is a tuple and `(x)` is `x`, so that comma has a meaning.
                let one_tuple =
                    word == ")" && commas == 1 && !is_call(&out[..bracket], out.get(bracket).map_or(0, |(at, _)| *at));
                if after_comma && !one_tuple {
                    out.pop();
                }
            }
            _ => {}
        }
        if word == ">>" {
            // Two closing `<...>` lists, which a formatter may separate.
            out.extend([(span.start, ">"), (span.start + 1, ">")]);
        } else {
            out.push((span.start, word));
        }
        i += 1;
        if let Some(close) = opaque_group(&pieces, i) {
            let inside = &text[pieces[i].0.start..pieces[close].0.end];
            out.push((pieces[i].0.start, inside));
            i = close + 1;
        }
    }
    out
}

/// Whether the `(` at offset `at`, after `before`, lists a function's parameters or arguments.
fn is_call(before: &[(usize, &str)], at: usize) -> bool {
    before.last().is_some_and(|(start, w)| {
        // `f::<T>(x)` calls, while `a > (x,)` compares.
        if *w == ">" {
            return start + 1 == at;
        }
        let name = w.starts_with(|c: char| c == '_' || c.is_alphabetic());
        name && !matches!(*w, "return" | "in" | "if" | "match" | "while" | "let" | "mut" | "else" | "break")
    })
}

/// If a clause's or `prove!`'s text opens at `at`, the index of its closing bracket.
fn opaque_group(pieces: &[(crate::syntax::Span, &str)], at: usize) -> Option<usize> {
    let word = |i: usize| pieces.get(i).map_or("", |(_, w)| *w);
    let before = word(at.checked_sub(1)?);
    let invocation = before == "!" && at >= 2 && word(at - 2).starts_with(|c: char| c == '_' || c.is_alphabetic());
    if word(at) != "{" || !(invocation || matches!(before, "requires" | "ensures" | "decreases")) {
        return None;
    }
    let mut depth = 0usize;
    for (i, (_, w)) in pieces.iter().enumerate().skip(at) {
        match *w {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.checked_sub(1)?,
            _ => {}
        }
        if depth == 0 {
            return Some(i);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
/// Doc.
fn f(a: u8, b: u8) -> (u8,) requires { a <
    b } { // why
    let y = g(a, b,);
    prove! { y ≡ a }
    (y,)
}
";

    #[test]
    fn layout_and_trailing_commas_may_change() {
        let laid_out = TEXT.replace("a: u8, b: u8", "\n    a: u8,\n    b: u8,\n").replace("g(a, b,)", "g(a, b)");
        same_program(TEXT, &laid_out).unwrap();
        same_program(&laid_out, TEXT).unwrap();
    }

    #[test]
    fn every_other_change_is_rejected_where_it_is() {
        for (from, to, at) in [
            ("(y,)", "(y)", "6:7"),
            ("g(a, b,)", "g(b, a)", "4:15"),
            ("/// Doc.", "/// Dog.", "1:1"),
            (" // why", "", "3:11"),
            ("a <\n    b", "a <\n  b", "2:38"),
            ("{ y ≡ a }", "{ y ≡  a }", "5:12"),
            ("(y,)\n}\n", "(y,)", "7:1"),
            ("b: u8)", "b: u16)", "2:16"),
        ] {
            let e = same_program(TEXT, &TEXT.replacen(from, to, 1)).expect_err(from).to_string();
            assert!(e.starts_with(at), "{from}: {e}");
        }
    }
}

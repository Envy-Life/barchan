//! The `.barchan` programs with an open file, analyzed as the editor has them now.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

use serde_json::{Value, json};

use super::files::Files;
use super::findings::Severity;
use super::program::{ProgramQuery, location_of, range_of};
use super::{Shown, Stamp, root_of, stamp};
use crate::format::Language;
use crate::lang;
use crate::lang::analysis::{Analysis, analyze};

/// How far above an open file a program's root is looked for.
const MAX_PARENTS: usize = 8;

#[derive(Default)]
pub struct Programs {
    analyses: Vec<Analysis>,
    /// The texts that the analyses are of. `None` when a file on disk may differ from what they read.
    seen: Option<BTreeMap<PathBuf, String>>,
    /// When to look at the text again, after an edit.
    pub due: Option<Instant>,
    /// Every file that the analyses rest on, those that were looked for and not found included.
    stamp: Stamp,
    /// What the editor shows now: each document's version and diagnostics.
    pub published: Shown,
}

pub fn is_program(path: &Path) -> bool {
    Language::of(path) == Some(Language::Program)
}

/// Where the root file of a program that `path` belongs to may be: `contract.barchan` beside it or above, up to the
/// project's directory.
fn roots_above(path: &Path) -> Vec<PathBuf> {
    let project = root_of(path);
    let mut out = vec![];
    for dir in path.ancestors().skip(1).take(MAX_PARENTS) {
        out.push(dir.join(lang::FILE));
        if Some(dir) == project.as_deref() || dir.join(".git").exists() {
            break;
        }
    }
    out
}

impl Programs {
    /// Notes that files on disk may have changed.
    pub fn forget(&mut self) {
        self.seen = None;
    }

    /// Notes what the programs' files look like on disk. Returns whether that changed.
    pub fn look(&mut self, files: &Files) -> bool {
        let found = self.analyses.iter().flat_map(|a| a.paths.iter().chain(&a.missing)).cloned();
        let roots = files.open.keys().filter(|p| is_program(p)).flat_map(|p| roots_above(p));
        let stamp = stamp(found.chain(roots));
        let changed = stamp != self.stamp;
        self.stamp = stamp;
        changed
    }

    /// Analyzes the programs again if a text changed since the last time.
    pub fn refresh(&mut self, files: &Files) {
        let open: BTreeMap<PathBuf, String> =
            files.open.iter().filter(|(p, _)| is_program(p)).map(|(p, d)| (p.clone(), d.text.clone())).collect();
        if self.seen.as_ref() == Some(&open) {
            return;
        }
        let mut roots: Vec<PathBuf> = vec![];
        for path in open.keys() {
            roots.extend(
                roots_above(path).into_iter().filter(|r| r.is_file() && !roots.contains(r)).collect::<Vec<_>>(),
            );
        }
        let reaches = |a: &Analysis, path: &PathBuf| a.paths.contains(path);
        let mut analyses: Vec<Analysis> = roots.iter().filter_map(|root| analyze(root, &open, true).ok()).collect();
        analyses.retain(|a| open.keys().any(|path| reaches(a, path)));
        // A file that no program reaches is checked by itself. It may still be the root of a program with another name.
        for path in open.keys() {
            if analyses.iter().any(|a| reaches(a, path)) {
                continue;
            }
            let deploys = path.file_name().is_some_and(|n| n == lang::FILE);
            if let Ok(found) = analyze(path, &open, deploys) {
                analyses.retain(|a| !reaches(&found, &a.paths[0]));
                analyses.push(found);
            }
        }
        self.analyses = analyses;
        self.seen = Some(open);
        self.look(files);
    }

    /// The programs' errors by file. A file of several programs has each error once.
    pub fn diagnostics(&self, files: &Files) -> BTreeMap<PathBuf, Vec<Value>> {
        let mut out: BTreeMap<PathBuf, Vec<Value>> = BTreeMap::new();
        for analysis in &self.analyses {
            for error in &analysis.errors {
                let related: Vec<Value> = error
                    .notes
                    .iter()
                    .map(|(span, message)| {
                        json!({ "location": location_of(analysis, files, *span), "message": message })
                    })
                    .collect();
                let diagnostic = json!({
                    "range": range_of(analysis, error.span),
                    "severity": Severity::Error as u8,
                    "source": "barchan check",
                    "message": error.message,
                    "relatedInformation": related,
                });
                let shown = out.entry(analysis.paths[error.span.file as usize].clone()).or_default();
                if !shown.contains(&diagnostic) {
                    shown.push(diagnostic);
                }
            }
        }
        out
    }

    pub fn all(&self) -> &[Analysis] {
        &self.analyses
    }

    /// The question about byte `at` of an open file. `None` when its path is not UTF-8.
    pub fn query<'q>(&'q self, files: &'q Files, path: &Path, at: usize) -> Option<ProgramQuery<'q>> {
        self.analyses.iter().find_map(|analysis| {
            let file = analysis.paths.iter().position(|p| p == path)?;
            Some(ProgramQuery { analysis, files, file, at })
        })
    }

    /// What an open project shows of its programs: the roots, for the log.
    pub fn summary(&self) -> String {
        let roots: HashSet<String> = self.analyses.iter().map(|a| a.paths[0].display().to_string()).collect();
        let mut roots: Vec<String> = roots.into_iter().collect();
        roots.sort();
        roots.join(", ")
    }
}

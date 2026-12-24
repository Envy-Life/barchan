//! What `barchan workspace` remembers of a member's last build, so that it can skip repeating it (RFC 0031).
//!
//! The build's own `build.json` says what its files came from, and `project::inspect_target` compares that with the
//! sources. A receipt adds the tools here, which `build.json` can't tell. It says nothing about tests. It is a cache
//! entry in the ignored `.barchan/` directory: a new clone has none, an unreadable one counts as none, and `evidence`
//! and `verify` never read it.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

use super::{lock, replace_file};
use crate::artifacts::pretty;
use crate::inputs::{self, digest};
use crate::project;
use crate::tools::solc::Profile;

const SCHEMA: &str = "barchan.workspace-receipt/3";

pub type Digests = BTreeMap<String, String>;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Receipt {
    schema: String,
    /// The digest of the `build.json` that the rest is about.
    pub build: String,
    /// `tools` when that build was made.
    pub tools: Digests,
}

impl Receipt {
    pub fn new(build: String, tools: Digests) -> Receipt {
        Receipt { schema: SCHEMA.to_owned(), build, tools }
    }

    fn path(dir: &Path, profile: Profile) -> PathBuf {
        dir.join(format!(".barchan/workspace-{}.json", profile.name()))
    }

    /// The receipt of the last build of the member in `dir`, if there is a readable one.
    pub fn read(dir: &Path, profile: Profile) -> Option<Receipt> {
        let receipt: Receipt = serde_json::from_slice(&fs::read(Receipt::path(dir, profile)).ok()?).ok()?;
        (receipt.schema == SCHEMA).then_some(receipt)
    }

    /// Records a build that the caller has just made.
    pub fn write(&self, dir: &Path, profile: Profile) -> Result<()> {
        let path = Receipt::path(dir, profile);
        fs::create_dir_all(dir.join(".barchan")).with_context(|| format!("could not write {}", path.display()))?;
        replace_file(&path, &pretty(&serde_json::to_value(self)?))
    }
}

/// The pinned version of each tool, and the digests of this binary and of the module's files that decide a proof.
pub fn tools(module: Option<&Path>) -> Result<Digests> {
    let mut tools = lock::toolchain(module)?;
    // A development build has the version of the release before it.
    let exe = env::current_exe().context("could not find the running barchan")?;
    tools.insert("barchan_binary".to_owned(), digest(&exe)?);
    // Only a member that needs no Rattle builds without the module.
    if let Ok(module) = project::locate_module(module) {
        let files = project::module_digests(&module)?;
        tools.extend(files.into_iter().map(|(name, sha256)| (format!("module file {name}"), sha256)));
    }
    Ok(tools)
}

/// The names whose digests differ.
pub fn changed(before: &Digests, after: &Digests) -> Vec<String> {
    let list = |digests: &Digests| -> Vec<(String, String)> { digests.clone().into_iter().collect() };
    inputs::changed(&list(before), &list(after))
}

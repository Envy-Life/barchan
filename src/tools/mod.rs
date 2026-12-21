//! The external programs rattle-evm drives: Bazel (and through it Rattle), solc, Anvil and Forge.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::time::SystemTime;

use anyhow::Result;

pub mod anvil;
pub mod bazel;
pub mod forge;
pub mod solc;

type VersionKey = (PathBuf, Option<SystemTime>, u64);

/// Caches verified external tool binaries by canonical path, modification time and byte length so repeated
/// version checks do not respawn the binary, while replacing the binary invalidates the entry.
pub(crate) struct VersionCache(OnceLock<Mutex<HashSet<VersionKey>>>);

impl VersionCache {
    pub(crate) const fn new() -> Self {
        Self(OnceLock::new())
    }

    pub(crate) fn check(&self, program: &Path, verify: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
        let key = cache_key(program);
        let cache = self.0.get_or_init(|| Mutex::new(HashSet::new()));
        if let Some(ref k) = key
            && cache.lock().unwrap_or_else(|e| e.into_inner()).contains(k)
        {
            return Ok(());
        }
        verify(program)?;
        if let Some(k) = key {
            cache.lock().unwrap_or_else(|e| e.into_inner()).insert(k);
        }
        Ok(())
    }
}

fn cache_key(program: &Path) -> Option<VersionKey> {
    let canonical = program.canonicalize().ok()?;
    let meta = std::fs::metadata(&canonical).ok()?;
    Some((canonical, meta.modified().ok(), meta.len()))
}

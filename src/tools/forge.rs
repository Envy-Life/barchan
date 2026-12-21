//! Runs version checks on the pinned `forge` binary (Foundry 1.5.1, RFC 0023).

use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use super::VersionCache;

/// The pinned Foundry release checked for `forge`.
pub const VERSION: &str = "1.5.1";

static VERSION_CACHE: VersionCache = VersionCache::new();

/// Fails unless `forge --version` reports the pinned Foundry release.
///
/// Verified binaries are cached by canonical path, modification time and byte length so repeated checks
/// do not respawn `forge --version`, while replacing the binary invalidates the cache entry.
pub fn check_version(forge: &Path) -> Result<()> {
    VERSION_CACHE.check(forge, |p| {
        let out =
            Command::new(p).arg("--version").output().with_context(|| format!("could not run {}", p.display()))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let first = text.lines().next().unwrap_or("?");
        if !out.status.success() || !first.contains(&format!("{VERSION}-v{VERSION}")) {
            bail!("{} is not Forge {VERSION}: {first}", p.display());
        }
        Ok(())
    })
}

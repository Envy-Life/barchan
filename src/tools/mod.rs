//! The external programs barchan drives: Bazel (and through it Rattle), solc, Anvil, Forge and Rattle's
//! formatter.

use std::collections::HashSet;
use std::fs;
use std::io::ErrorKind;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::SystemTime;

use anyhow::{Context, Result, bail};

pub mod anvil;
pub mod bazel;
pub mod forge;
pub mod formatter;
pub mod solc;

/// Exclusive temporary directory created with `mkdir` (atomic on POSIX) and removed on drop.
pub struct ScratchDir(PathBuf);

impl ScratchDir {
    /// Creates a new uniquely named directory under the system temp directory.
    pub fn new(prefix: &str) -> Result<Self> {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        let base = std::env::temp_dir();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("{prefix}{pid}-{seq}"));
            match fs::create_dir(&candidate) {
                Ok(()) => return Ok(Self(candidate)),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e).with_context(|| format!("could not create {}", candidate.display())),
            }
        }
        bail!("could not allocate a unique temporary directory under {}", base.display());
    }

    /// Path to the created temporary directory.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        // Bazel leaves directories without the write bit, which nothing can be removed from.
        let removed = fs::remove_dir_all(&self.0).or_else(|_| {
            make_writable(&self.0)?;
            fs::remove_dir_all(&self.0)
        });
        if let Err(e) = removed {
            eprintln!("warning: could not remove {}: {e}", self.0.display());
        }
    }
}

/// Gives the owner every permission on `dir` and the directories below it, without following links.
fn make_writable(dir: &Path) -> std::io::Result<()> {
    fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            make_writable(&entry.path())?;
        }
    }
    Ok(())
}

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

/// External tools invoked by `barchan`, each with its pinned `.toolchain/bin/` name and `PATH` fallback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tool {
    Solc,
    Bazel,
    Anvil,
    Forge,
    /// Rattle's own source formatter, built from the pinned revision (RFC 0031).
    Formatter,
}

impl Tool {
    /// Expected binary name inside `<prefix>/.toolchain/bin/`.
    pub fn toolchain_name(self) -> &'static str {
        match self {
            Tool::Solc => "solc-0.8.30",
            Tool::Bazel => "bazel",
            Tool::Anvil => "anvil",
            Tool::Forge => "forge",
            Tool::Formatter => "rattle-format",
        }
    }

    /// Bare program name used as a fallback on `PATH`.
    pub fn fallback_name(self) -> &'static str {
        match self {
            Tool::Solc => "solc",
            Tool::Bazel => "bazel",
            Tool::Anvil => "anvil",
            Tool::Forge => "forge",
            Tool::Formatter => "rattle-format",
        }
    }

    /// Resolves this tool from an optional explicit override, then `<ancestor>/.toolchain/bin/`, then `PATH`.
    pub fn resolve(self, explicit: Option<&Path>) -> PathBuf {
        resolve_tool(explicit, self.toolchain_name(), self.fallback_name())
    }
}

fn cached_current_exe() -> Option<&'static Path> {
    static CURRENT_EXE: OnceLock<Option<PathBuf>> = OnceLock::new();
    CURRENT_EXE.get_or_init(|| std::env::current_exe().ok().map(|p| p.canonicalize().unwrap_or(p))).as_deref()
}

/// Resolves an external tool path when no explicit flag or `BARCHAN_*` environment variable was given.
///
/// Search order:
/// 1. `explicit` (from CLI flag or `BARCHAN_*` env var), if non-empty.
/// 2. `<ancestor>/.toolchain/bin/<toolchain_name>` for each ancestor of the running `barchan` binary
///    (supporting both `<prefix>/bin/barchan` standalone installations and `<checkout>/target/{debug,release}/barchan`).
/// 3. Bare `fallback` program name resolved on `PATH`.
pub fn resolve_tool(explicit: Option<&Path>, toolchain_name: &str, fallback: &str) -> PathBuf {
    resolve_tool_with(explicit, cached_current_exe(), toolchain_name, fallback)
}

/// Pure helper backing [`resolve_tool`] for deterministic unit testing with a synthetic executable path.
pub fn resolve_tool_with(explicit: Option<&Path>, exe: Option<&Path>, toolchain_name: &str, fallback: &str) -> PathBuf {
    if let Some(p) = explicit
        && !p.as_os_str().is_empty()
    {
        return p.to_path_buf();
    }
    if let Some(exe_path) = exe {
        let resolved = exe_path.canonicalize().unwrap_or_else(|_| exe_path.to_path_buf());
        for ancestor in resolved.ancestors().skip(1) {
            let candidate = ancestor.join(".toolchain").join("bin").join(toolchain_name);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    PathBuf::from(fallback)
}

fn cache_key(program: &Path) -> Option<VersionKey> {
    let canonical = program.canonicalize().ok()?;
    let meta = std::fs::metadata(&canonical).ok()?;
    Some((canonical, meta.modified().ok(), meta.len()))
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn a_scratch_directory_goes_even_without_write_bits_and_leaves_links_alone() {
        let outside = tempfile::tempdir().unwrap();
        fs::write(outside.path().join("kept"), "").unwrap();
        let scratch = ScratchDir::new("barchan-test-").unwrap();
        let path = scratch.path().to_owned();
        let sealed = path.join("a/b");
        fs::create_dir_all(&sealed).unwrap();
        fs::write(sealed.join("file"), "").unwrap();
        std::os::unix::fs::symlink(outside.path(), sealed.join("link")).unwrap();
        fs::set_permissions(outside.path(), fs::Permissions::from_mode(0o500)).unwrap();
        fs::set_permissions(&sealed, fs::Permissions::from_mode(0o555)).unwrap();
        drop(scratch);
        assert!(!path.exists());
        assert!(outside.path().join("kept").exists());
        assert_eq!(fs::metadata(outside.path()).unwrap().permissions().mode() & 0o777, 0o500);
        fs::set_permissions(outside.path(), fs::Permissions::from_mode(0o700)).unwrap();
    }

    #[test]
    fn resolve_tool_prefers_explicit_then_prefix_toolchain_then_fallback() {
        let tmp = tempfile::tempdir().unwrap();
        let prefix = tmp.path().join("prefix");
        let bin_dir = prefix.join("bin");
        let tc_bin = prefix.join(".toolchain/bin");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(&tc_bin).unwrap();

        let exe = bin_dir.join("barchan");
        let solc = tc_bin.join("solc-0.8.30");
        fs::write(&exe, b"").unwrap();
        fs::write(&solc, b"").unwrap();

        // Explicit always wins.
        let explicit = PathBuf::from("/custom/solc");
        assert_eq!(resolve_tool_with(Some(&explicit), Some(&exe), "solc-0.8.30", "solc"), explicit);

        // Standalone prefix `<prefix>/bin/barchan` finds `<prefix>/.toolchain/bin/solc-0.8.30`.
        assert_eq!(resolve_tool_with(None, Some(&exe), "solc-0.8.30", "solc"), solc.canonicalize().unwrap());

        // Empty explicit falls through to prefix discovery.
        assert_eq!(
            resolve_tool_with(Some(Path::new("")), Some(&exe), "solc-0.8.30", "solc"),
            solc.canonicalize().unwrap()
        );

        // Missing tool in prefix falls back to bare name on PATH.
        assert_eq!(resolve_tool_with(None, Some(&exe), "anvil", "anvil"), PathBuf::from("anvil"));

        // Checkout `<checkout>/target/release/barchan` finds `<checkout>/.toolchain/bin/bazel`.
        let checkout = tmp.path().join("checkout");
        let checkout_exe = checkout.join("target/release/barchan");
        let checkout_bazel = checkout.join(".toolchain/bin/bazel");
        fs::create_dir_all(checkout_exe.parent().unwrap()).unwrap();
        fs::create_dir_all(checkout_bazel.parent().unwrap()).unwrap();
        fs::write(&checkout_exe, b"").unwrap();
        fs::write(&checkout_bazel, b"").unwrap();
        assert_eq!(
            resolve_tool_with(None, Some(&checkout_exe), "bazel", "bazel"),
            checkout_bazel.canonicalize().unwrap()
        );
    }

    #[test]
    fn solc_toolchain_name_matches_pinned_version() {
        let semver = solc::VERSION.split('+').next().expect("solc::VERSION has semver prefix");
        assert_eq!(Tool::Solc.toolchain_name(), format!("solc-{semver}"));
    }
}

//! Content-fingerprint watcher for `barchan watch` (RFC 0023).
//!
//! Polling by file content SHA-256 avoids extra dependencies and editor save-rename races. A watch cycle
//! snapshots inputs before a build and again immediately after: if newer edits arrived during the build, the
//! finished build is reported as stale and a fresh rebuild starts immediately so outdated inputs are never
//! reported as current.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::ErrorKind;
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, SystemTime};

use anyhow::{Context, Result};
use sha2::{Digest, Sha256};

use crate::artifacts::sha256_hex;
use crate::inputs::{self, SOURCE_DIRS, is_ignored_entry};
use crate::lang;
use crate::wrapper;

/// Minimum age required for both `mtime` and `ctime` before a cached digest can be reused without re-reading.
#[cfg(unix)]
const RACILY_CLEAN_WINDOW: Duration = Duration::from_secs(2);

/// Racily-clean stat cache avoiding redundant file reads across watch polls.
///
/// A cached SHA-256 digest is only reused for non-symlink regular files whose `(dev, ino, len, mtime, ctime)`
/// match and whose timestamps were at least 2 seconds older than the scan start time when cached, so rapid
/// same-millisecond or same-length edits are never missed.
#[derive(Debug, Default)]
pub struct StatCache {
    #[cfg(unix)]
    entries: HashMap<PathBuf, CachedStat>,
    #[cfg(unix)]
    generation: u64,
}

#[cfg(unix)]
#[derive(Debug, Clone)]
struct CachedStat {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: (i64, i64),
    ctime: (i64, i64),
    sha256: String,
    safe_to_reuse: bool,
    last_seen: u64,
}

impl StatCache {
    #[cfg(unix)]
    fn begin_scan(&mut self) {
        self.generation = self.generation.wrapping_add(1);
    }

    #[cfg(not(unix))]
    fn begin_scan(&mut self) {}

    #[cfg(unix)]
    fn prune_unseen(&mut self) {
        let generation = self.generation;
        self.entries.retain(|_, entry| entry.last_seen == generation);
    }

    #[cfg(not(unix))]
    fn prune_unseen(&mut self) {}

    #[cfg(unix)]
    fn hash_regular_file(&mut self, path: &Path, meta: &fs::Metadata, now: SystemTime) -> Result<Option<String>> {
        let dev = meta.dev();
        let ino = meta.ino();
        let len = meta.len();
        let mtime = (meta.mtime(), meta.mtime_nsec());
        let ctime = (meta.ctime(), meta.ctime_nsec());

        if let Some(entry) = self.entries.get_mut(path)
            && entry.safe_to_reuse
            && entry.dev == dev
            && entry.ino == ino
            && entry.len == len
            && entry.mtime == mtime
            && entry.ctime == ctime
        {
            entry.last_seen = self.generation;
            return Ok(Some(entry.sha256.clone()));
        }

        let bytes = match fs::read(path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e).with_context(|| format!("could not read {}", path.display())),
        };
        let sha256 = sha256_hex(&bytes);
        let safe_to_reuse = is_older_than_window(mtime.0, mtime.1, now) && is_older_than_window(ctime.0, ctime.1, now);
        self.entries.insert(
            path.to_path_buf(),
            CachedStat {
                dev,
                ino,
                len,
                mtime,
                ctime,
                sha256: sha256.clone(),
                safe_to_reuse,
                last_seen: self.generation,
            },
        );
        Ok(Some(sha256))
    }
}

#[cfg(unix)]
fn is_older_than_window(sec: i64, nsec: i64, now: SystemTime) -> bool {
    let Ok(now_since_epoch) = now.duration_since(SystemTime::UNIX_EPOCH) else {
        return false;
    };
    let Some(cutoff) = now_since_epoch.checked_sub(RACILY_CLEAN_WINDOW) else {
        return false;
    };
    if sec < 0 {
        return true;
    }
    let Ok(nsec_u32) = u32::try_from(nsec) else {
        return false;
    };
    Duration::new(sec as u64, nsec_u32) <= cutoff
}

/// Which project files a watch session monitors for edits.
#[derive(Debug, Clone)]
pub struct WatchTarget {
    /// Root directory of the standalone project or in-repo crate.
    pub root: PathBuf,
    /// Whether `root` is a standalone author project (`barchan.json`) rather than an in-repo crate.
    pub standalone: bool,
    /// Whether to also watch test files (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`).
    pub include_tests: bool,
    /// Optional custom relative oracle path from `barchan.json` (watched when `include_tests` is true).
    pub oracle_rel: Option<PathBuf>,
}

/// Content hashes of all watched inputs at one point in time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Snapshot {
    /// Relative path -> lowercase SHA-256 hex digest (or `<non-file:{ft:?}>` marker).
    pub files: BTreeMap<String, String>,
    /// Combined SHA-256 digest over all `(path, file_digest)` entries in sorted order.
    pub digest: String,
}

impl Snapshot {
    /// Captures a content-hash snapshot of every watched file under `target.root`.
    pub fn capture(target: &WatchTarget) -> Result<Self> {
        Self::capture_inner(target, None)
    }

    /// Captures a content-hash snapshot using a racily-clean [`StatCache`] to skip reading unchanged files.
    pub fn capture_cached(target: &WatchTarget, cache: &mut StatCache) -> Result<Self> {
        Self::capture_inner(target, Some(cache))
    }

    fn capture_inner(target: &WatchTarget, mut cache: Option<&mut StatCache>) -> Result<Self> {
        let now = SystemTime::now();
        if let Some(c) = cache.as_deref_mut() {
            c.begin_scan();
        }

        let mut files = BTreeMap::new();
        let top_files: &[&str] = if target.standalone {
            &["barchan.json", "CONTRACT", "EVM.json"]
        } else {
            &["BUILD.bazel", "CONTRACT", "EVM.json"]
        };
        // A program's imports and shared crate may lie outside `root`, and an edit can change which files they are.
        if wrapper::present_named(&target.root, lang::FILE)? {
            for name in inputs::program_files(&target.root)? {
                record_if_present(&target.root, &name, &mut files, cache.as_deref_mut(), now)?;
            }
        }
        for name in top_files {
            record_if_present(&target.root, name, &mut files, cache.as_deref_mut(), now)?;
        }
        if target.include_tests {
            for name in ["ORACLE", "VECTORS", "SCENARIOS", "SETS"] {
                record_if_present(&target.root, name, &mut files, cache.as_deref_mut(), now)?;
            }
            if let Some(ref oracle_rel) = target.oracle_rel {
                let rel = oracle_rel.to_string_lossy();
                if !files.contains_key(rel.as_ref()) {
                    record_if_present(&target.root, &rel, &mut files, cache.as_deref_mut(), now)?;
                }
            }
        }
        for sub in SOURCE_DIRS {
            let dir = target.root.join(sub);
            if dir.is_dir() {
                walk_dir(&target.root, &dir, &mut files, cache.as_deref_mut(), now)?;
            }
        }

        if let Some(c) = cache {
            c.prune_unseen();
        }

        let mut hasher = Sha256::new();
        for (rel, sha) in &files {
            hasher.update(rel.as_bytes());
            hasher.update([0]);
            hasher.update(sha.as_bytes());
            hasher.update(b"\n");
        }
        let digest = hex::encode(hasher.finalize());
        Ok(Self { files, digest })
    }

    /// Relative paths added, removed or modified between `self` and `other`, sorted.
    pub fn diff(&self, other: &Self) -> Vec<String> {
        let mut out = Vec::new();
        for (path, sha) in &self.files {
            if other.files.get(path) != Some(sha) {
                out.push(path.clone());
            }
        }
        for path in other.files.keys() {
            if !self.files.contains_key(path) {
                out.push(path.clone());
            }
        }
        out.sort();
        out.dedup();
        out
    }
}

/// Polling and debounce timings for `barchan watch`.
#[derive(Debug, Clone, Copy)]
pub struct WatchConfig {
    /// Delay between filesystem polls while idle.
    pub interval: Duration,
    /// Quiet period required after a detected edit before starting a rebuild.
    pub debounce: Duration,
    /// Optional cap on rebuild cycles (useful for automated checks).
    pub max_runs: Option<u64>,
}

impl Default for WatchConfig {
    fn default() -> Self {
        Self { interval: Duration::from_millis(200), debounce: Duration::from_millis(150), max_runs: None }
    }
}

/// Polls `target` until its content snapshot differs from `previous`, then waits for rapid edits to settle.
pub fn wait_for_change(target: &WatchTarget, previous: &Snapshot, config: &WatchConfig) -> Result<Snapshot> {
    let mut cache = StatCache::default();
    wait_for_change_cached(target, previous, config, &mut cache)
}

/// Polls `target` using `cache` until its content snapshot differs from `previous`, then settles rapid edits.
pub fn wait_for_change_cached(
    target: &WatchTarget,
    previous: &Snapshot,
    config: &WatchConfig,
    cache: &mut StatCache,
) -> Result<Snapshot> {
    loop {
        thread::sleep(config.interval);
        let current = Snapshot::capture_cached(target, cache)?;
        if current.digest != previous.digest {
            return settle_from_cached(target, current, config.debounce, cache);
        }
    }
}

/// Waits until two snapshots separated by `debounce` agree, coalescing rapid bursts of writes.
pub fn settle_from(target: &WatchTarget, current: Snapshot, debounce: Duration) -> Result<Snapshot> {
    let mut cache = StatCache::default();
    settle_from_cached(target, current, debounce, &mut cache)
}

/// Waits until two cached snapshots separated by `debounce` agree, coalescing rapid bursts of writes.
pub fn settle_from_cached(
    target: &WatchTarget,
    mut current: Snapshot,
    debounce: Duration,
    cache: &mut StatCache,
) -> Result<Snapshot> {
    if debounce.is_zero() {
        return Ok(current);
    }
    loop {
        thread::sleep(debounce);
        let next = Snapshot::capture_cached(target, cache)?;
        if next.digest == current.digest {
            return Ok(next);
        }
        current = next;
    }
}

fn record_entry(
    path: &Path,
    ft: fs::FileType,
    rel: String,
    out: &mut BTreeMap<String, String>,
    cache: Option<&mut StatCache>,
    now: SystemTime,
) -> Result<()> {
    #[cfg(not(unix))]
    let _ = (cache, now);

    if ft.is_file() {
        #[cfg(unix)]
        if let Some(cache) = cache {
            let meta = match path.symlink_metadata() {
                Ok(m) => m,
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
                Err(e) => return Err(e).with_context(|| format!("could not stat {}", path.display())),
            };
            if meta.is_file() {
                if let Some(sha) = cache.hash_regular_file(path, &meta, now)? {
                    out.insert(rel, sha);
                }
                return Ok(());
            }
            return record_entry(path, meta.file_type(), rel, out, None, now);
        }
        match fs::read(path) {
            Ok(bytes) => {
                out.insert(rel, sha256_hex(&bytes));
            }
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e).with_context(|| format!("could not read {}", path.display())),
        }
        return Ok(());
    }

    // Always hash symlinks directly without consulting the stat cache.
    if ft.is_symlink() && fs::metadata(path).map(|m| m.is_file()).unwrap_or(false) {
        match fs::read(path) {
            Ok(bytes) => {
                out.insert(rel, sha256_hex(&bytes));
            }
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e).with_context(|| format!("could not read {}", path.display())),
        }
    } else {
        out.insert(rel, format!("<non-file:{ft:?}>"));
    }
    Ok(())
}

fn record_if_present(
    root: &Path,
    name: &str,
    out: &mut BTreeMap<String, String>,
    cache: Option<&mut StatCache>,
    now: SystemTime,
) -> Result<()> {
    let path = root.join(name);
    let sym_meta = match path.symlink_metadata() {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).with_context(|| format!("could not stat {}", path.display())),
    };
    record_entry(&path, sym_meta.file_type(), name.to_owned(), out, cache, now)
}

fn walk_dir(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, String>,
    mut cache: Option<&mut StatCache>,
    now: SystemTime,
) -> Result<()> {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).with_context(|| format!("could not read {}", dir.display())),
    };
    for entry in entries {
        let entry = match entry {
            Ok(e) => e,
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(e.into()),
        };
        if is_ignored_entry(&entry.file_name()) {
            continue;
        }
        let path = entry.path();
        let ft = match entry.file_type() {
            Ok(ft) => ft,
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(e.into()),
        };
        if ft.is_dir() {
            walk_dir(root, &path, out, cache.as_deref_mut(), now)?;
        } else {
            let rel = path.strip_prefix(root)?.to_string_lossy().into_owned();
            record_entry(&path, ft, rel, out, cache.as_deref_mut(), now)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshot_tracks_source_proof_and_contract_edits() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("proofs")).unwrap();
        fs::write(root.join("barchan.json"), "{}\n").unwrap();
        fs::write(root.join("src/lib.rt"), "v1\n").unwrap();
        fs::write(root.join("proofs/Lib.antt"), "p1\n").unwrap();
        fs::write(root.join("src/.swp"), "ignored\n").unwrap();
        fs::write(root.join("src/lib.rt~"), "ignored\n").unwrap();

        let target = WatchTarget { root: root.to_path_buf(), standalone: true, include_tests: false, oracle_rel: None };
        let s1 = Snapshot::capture(&target).unwrap();
        assert_eq!(s1.files.keys().cloned().collect::<Vec<_>>(), ["barchan.json", "proofs/Lib.antt", "src/lib.rt"]);

        // Editing source changes digest and names src/lib.rt.
        fs::write(root.join("src/lib.rt"), "v2\n").unwrap();
        let s2 = Snapshot::capture(&target).unwrap();
        assert_ne!(s1.digest, s2.digest);
        assert_eq!(s1.diff(&s2), ["src/lib.rt"]);

        // Adding CONTRACT changes digest and names CONTRACT.
        fs::write(root.join("CONTRACT"), "item f(uint256) -> (uint256)\n").unwrap();
        let s3 = Snapshot::capture(&target).unwrap();
        assert_eq!(s2.diff(&s3), ["CONTRACT"]);

        // Editing proofs/Lib.antt changes digest and names proofs/Lib.antt.
        fs::write(root.join("proofs/Lib.antt"), "p2\n").unwrap();
        let s4 = Snapshot::capture(&target).unwrap();
        assert_eq!(s3.diff(&s4), ["proofs/Lib.antt"]);
    }

    #[test]
    fn stat_cache_catches_rapid_edits_symlinks_custom_oracle_and_dedups_default_oracle() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("proj");
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();
        fs::write(root.join("barchan.json"), "{}\n").unwrap();
        fs::write(root.join("src/lib.rt"), "v1\n").unwrap();
        fs::write(root.join("ORACLE"), "inc add 1\n").unwrap();
        fs::write(root.join("tests/custom.oracle"), "inc add 1\n").unwrap();

        let outside = tmp.path().join("outside.rt");
        fs::write(&outside, "a\n").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("src/linked.rt")).unwrap();

        let mut cache = StatCache::default();
        let target = WatchTarget {
            root: root.clone(),
            standalone: true,
            include_tests: true,
            oracle_rel: Some(PathBuf::from("tests/custom.oracle")),
        };

        // (a) Rapid same-length edit (`v1\n` -> `v2\n`) is never missed even within the same millisecond.
        let s1 = Snapshot::capture_cached(&target, &mut cache).unwrap();
        assert_eq!(s1.files.get("src/lib.rt").map(String::as_str), Some(sha256_hex(b"v1\n").as_str()));
        #[cfg(unix)]
        assert!(!cache.entries[&root.join("src/lib.rt")].safe_to_reuse);

        fs::write(root.join("src/lib.rt"), "v2\n").unwrap();
        let s2 = Snapshot::capture_cached(&target, &mut cache).unwrap();
        assert_ne!(s1.digest, s2.digest);
        assert_eq!(s1.diff(&s2), ["src/lib.rt"]);
        assert_eq!(s2.files.get("src/lib.rt").map(String::as_str), Some(sha256_hex(b"v2\n").as_str()));

        // (b) Symlink-to-file edits are detected and symlinks are never cached.
        #[cfg(unix)]
        assert!(!cache.entries.contains_key(&root.join("src/linked.rt")));
        fs::write(&outside, "b\n").unwrap();
        let s3 = Snapshot::capture_cached(&target, &mut cache).unwrap();
        assert_eq!(s2.diff(&s3), ["src/linked.rt"]);
        assert_eq!(s3.files.get("src/linked.rt").map(String::as_str), Some(sha256_hex(b"b\n").as_str()));

        // (c) Custom oracle_rel edits are detected.
        fs::write(root.join("tests/custom.oracle"), "inc add 2\n").unwrap();
        let s4 = Snapshot::capture_cached(&target, &mut cache).unwrap();
        assert_eq!(s3.diff(&s4), ["tests/custom.oracle"]);
        assert_eq!(s4.files.get("tests/custom.oracle").map(String::as_str), Some(sha256_hex(b"inc add 2\n").as_str()));

        // (d) Duplicate "ORACLE" when oracle_rel == Some("ORACLE") is not double-counted, and removed paths are pruned.
        let dup_oracle_target = WatchTarget {
            root: root.clone(),
            standalone: true,
            include_tests: true,
            oracle_rel: Some(PathBuf::from("ORACLE")),
        };
        let none_oracle_target =
            WatchTarget { root: root.clone(), standalone: true, include_tests: true, oracle_rel: None };
        let s_dup = Snapshot::capture_cached(&dup_oracle_target, &mut cache).unwrap();
        let s_none = Snapshot::capture(&none_oracle_target).unwrap();
        assert_eq!(s_dup, s_none);
        assert_eq!(s_dup.files.keys().filter(|k| k.as_str() == "ORACLE").count(), 1);
        #[cfg(unix)]
        {
            assert!(!cache.entries.contains_key(&root.join("tests/custom.oracle")));

            // Verify 2-second racily-clean boundary and cache reuse once timestamps are old enough.
            let t = SystemTime::UNIX_EPOCH + Duration::from_secs(1_700_000_010);
            assert!(is_older_than_window(1_700_000_008, 0, t));
            assert!(!is_older_than_window(1_700_000_008, 1, t));
            assert!(!is_older_than_window(1_700_000_020, 0, t));

            let lib_path = root.join("src/lib.rt");
            let meta = lib_path.symlink_metadata().unwrap();
            let future_now = SystemTime::now() + Duration::from_secs(5);
            let h1 = cache.hash_regular_file(&lib_path, &meta, future_now).unwrap().unwrap();
            assert!(cache.entries[&lib_path].safe_to_reuse);
            assert_eq!(h1, sha256_hex(b"v2\n"));
            // Second call with matching stat reuses cached digest when safe_to_reuse is true.
            cache.entries.get_mut(&lib_path).unwrap().sha256 = "sentinel".to_owned();
            let h2 = cache.hash_regular_file(&lib_path, &meta, future_now).unwrap().unwrap();
            assert_eq!(h2, "sentinel");
        }
    }
}

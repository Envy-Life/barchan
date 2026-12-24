//! Where a project's checks run: a directory in the project's own `.barchan/`.
//!
//! A server that is killed cannot remove its directory. So each is numbered and locked while it is in use, and the next
//! server takes over the first one that is free.

use std::fs::{self, File, TryLockError};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use crate::project::ensure_real_dir;

/// More servers than this at once on one project get no checks.
const MAX_SERVERS: usize = 64;

/// An empty directory that no other server uses.
pub struct Scratch {
    dir: PathBuf,
    /// Locked until it is closed. The system closes it for a killed server.
    _lock: File,
}

impl Scratch {
    pub fn claim(root: &Path) -> Result<Self> {
        let state = root.join(".barchan");
        let all = state.join("editor");
        ensure_real_dir(&state)?;
        ensure_real_dir(&all)?;
        for n in 0..MAX_SERVERS {
            let path = all.join(format!("{n}.lock"));
            let lock = File::create(&path).with_context(|| format!("could not write {}", path.display()))?;
            match lock.try_lock() {
                Ok(()) => {}
                Err(TryLockError::WouldBlock) => continue,
                Err(TryLockError::Error(e)) => {
                    return Err(e).with_context(|| format!("could not lock {}", path.display()));
                }
            }
            let dir = all.join(n.to_string());
            if dir.symlink_metadata().is_ok() {
                fs::remove_dir_all(&dir).with_context(|| format!("could not remove {}", dir.display()))?;
            }
            fs::create_dir(&dir).with_context(|| format!("could not create {}", dir.display()))?;
            return Ok(Self { dir, _lock: lock });
        }
        bail!("{MAX_SERVERS} servers already check {}", root.display())
    }

    pub fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // The next server removes what is left.
        let _ = fs::remove_dir_all(&self.dir);
    }
}

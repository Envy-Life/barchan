//! Runs Rattle's source formatter (RFC 0031), which `scripts/setup-toolchain.sh` builds from the pinned revision.
//!
//! It formats files in place, so each run gets its own copy of the text and never sees the author's file.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};

use super::{ScratchDir, VersionCache};

static CHECKED: VersionCache = VersionCache::new();

/// Lays out Rattle source. Fails with the formatter's own message if it refuses the text.
pub fn run(program: &Path, text: &str) -> Result<String> {
    let dir = ScratchDir::new("barchan-format-")?;
    let file = dir.path().join("source.rt");
    fs::write(&file, text).with_context(|| format!("could not write {}", file.display()))?;
    let out = Command::new(program).arg(&file).output().with_context(|| {
        format!("could not run {}; run `scripts/setup-toolchain.sh --only rattle-format`", program.display())
    })?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        // Name the text, not our copy of it.
        let message = stderr.trim().replace(&format!("{}: ", file.display()), "");
        bail!("{}", message.strip_prefix("error: ").unwrap_or(&message));
    }
    fs::read_to_string(&file).with_context(|| format!("could not read what {} wrote", program.display()))
}

/// Fails unless `program` lays out a small function as Rattle's formatter does. It has no `--version`.
pub fn check(program: &Path) -> Result<()> {
    CHECKED.check(program, |p| {
        let got = run(p, "fn f(x:u8)->u8{x}\n")?;
        ensure!(
            got == "fn f(x: u8) -> u8 {\n    x\n}\n",
            "{} is not Rattle's formatter: it wrote {got:?}",
            p.display()
        );
        Ok(())
    })
}

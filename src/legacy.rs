//! Names from before the Barchan rename (RFC 0028).
//!
//! The rename is a clean break: nothing reads the old manifest, schemas, MIR header or environment
//! variables. This module only recognizes them, so a reader can reject one with a pointer to the
//! migration guide instead of a generic "unsupported" error, before anything is written.

use std::path::Path;

use anyhow::{Result, bail};

use crate::wrapper;

/// The project manifest name before the rename.
pub const MANIFEST_FILE: &str = "rattle-evm.json";

/// The repository-relative migration guide named by every rejection.
pub const GUIDE: &str = "docs/migrating-to-barchan.md";

const NAMESPACE: &str = "rattle-evm";
const ENV_PREFIX: &str = "RATTLE_EVM_";

/// Whether `id` (a schema identifier or MIR header) carries the old namespace.
pub fn is_legacy_id(id: &str) -> bool {
    id.starts_with(NAMESPACE)
}

/// A sentence to append to an "unsupported schema" error when `found` is a pre-rename identifier.
pub fn schema_note(found: &str) -> String {
    if is_legacy_id(found.trim_matches('"')) {
        format!(
            "; `{}` predates the Barchan rename; regenerate it with this tool (see {GUIDE})",
            found.trim_matches('"')
        )
    } else {
        String::new()
    }
}

/// Fails if `dir` holds a pre-rename project manifest, alone or beside `new_manifest`.
///
/// Checked before a project is loaded, scaffolded or built, so a failure leaves every file as it was.
pub fn check_project_dir(dir: &Path, new_manifest: &str) -> Result<()> {
    if !wrapper::present_named(dir, MANIFEST_FILE)? {
        // A manifest that kept the former schema would otherwise reach readers that tolerate a broken
        // manifest, such as `status`, and be reported as merely stale.
        if let Ok(text) = std::fs::read_to_string(dir.join(new_manifest))
            && text.contains("\"rattle-evm.project/")
        {
            bail!(
                "{}: schema `rattle-evm.project/1` predates the Barchan rename; set it to \"barchan.project/1\" (see {GUIDE})",
                dir.join(new_manifest).display()
            );
        }
        return Ok(());
    }
    let legacy = dir.join(MANIFEST_FILE);
    if wrapper::present_named(dir, new_manifest)? {
        bail!(
            "{} and {new_manifest} both exist; keep one. Remove {MANIFEST_FILE} once {new_manifest} holds the project (see {GUIDE})",
            legacy.display()
        );
    }
    bail!(
        "{} is a project manifest from before the Barchan rename; rename it to {new_manifest} and set its schema to \
         \"barchan.project/1\" (see {GUIDE})",
        legacy.display()
    )
}

/// Fails if any `RATTLE_EVM_*` variable is set, since Barchan reads only `BARCHAN_*` and would silently
/// ignore it.
pub fn check_env() -> Result<()> {
    let mut stale: Vec<String> =
        std::env::vars_os().filter_map(|(k, _)| k.into_string().ok()).filter(|k| k.starts_with(ENV_PREFIX)).collect();
    if stale.is_empty() {
        return Ok(());
    }
    stale.sort();
    let renames: Vec<String> = stale.iter().map(|k| format!("{k} -> BARCHAN_{}", &k[ENV_PREFIX.len()..])).collect();
    bail!(
        "environment variables from before the Barchan rename are set and would be ignored: {}. Rename or unset \
         them, for example by re-running `eval \"$(scripts/setup-toolchain.sh --env)\"` in a new shell (see {GUIDE})",
        renames.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn legacy_manifest_alone_or_beside_new_one_is_rejected() {
        let tmp = tempfile::tempdir().unwrap();
        check_project_dir(tmp.path(), "barchan.json").unwrap();
        fs::write(tmp.path().join(MANIFEST_FILE), "{}").unwrap();
        let alone = check_project_dir(tmp.path(), "barchan.json").unwrap_err().to_string();
        assert!(alone.contains("rename it to barchan.json") && alone.contains(GUIDE), "{alone}");
        fs::write(tmp.path().join("barchan.json"), "{}").unwrap();
        let both = check_project_dir(tmp.path(), "barchan.json").unwrap_err().to_string();
        assert!(both.contains("both exist"), "{both}");
    }

    #[test]
    fn schema_note_names_only_legacy_identifiers() {
        assert!(schema_note("\"rattle-evm.build/4\"").contains(GUIDE));
        assert!(schema_note("rattle-evm-mir").contains("predates"));
        assert_eq!(schema_note("\"barchan.build/9\""), "");
    }
}

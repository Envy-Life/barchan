//! The `inputs` of a program's manifest: which files a build reads, by its proof status.

use std::ffi::OsStr;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use super::proof::{UNCHECKED, is_digest, split_label};
use super::{SOURCES_FILE, digest_entry, source_digests};
use crate::inputs::{SOURCE_DIRS, is_ignored_entry};
use crate::lang::ir::Program;
use crate::lang::load::relative;
use crate::mir::export::Export;
use crate::project::{MANIFEST_FILE, staged_package};
use crate::workspace;

/// Fails unless `inputs` names files that a build of `program` with this `proof` reads, every one it can't do without,
/// and the sources' own digests. `proof` must have passed `proof::check`. The other files aren't published, so their
/// digests, and whether a further file of the items' crate is missing, show only in the project itself.
pub(super) fn check(
    inputs: &Value,
    proof: &Value,
    program: &Program,
    export: Option<&Export>,
    name: &str,
) -> Result<()> {
    let inputs = inputs.as_object().context("build.json: `inputs` is missing")?;
    for (file, input) in inputs {
        let sha256 = input["sha256"].as_str().filter(|s| is_digest(s));
        ensure!(sha256.is_some_and(|s| *input == digest_entry(s)), "build.json: `inputs.{file}` is no digest");
    }
    let own = source_digests(&program.sources);
    for (path, sha256) in &own {
        ensure!(
            inputs.get(path).is_some_and(|i| i["sha256"] == *sha256),
            "build.json: the input digest of {path} does not match {SOURCES_FILE}"
        );
    }

    let status = proof["status"].as_str().unwrap_or_default();
    let read = match export {
        None => Read { required: vec![], optional: vec![MANIFEST_FILE.to_owned()], dirs: vec![] },
        Some(_) if status == UNCHECKED => {
            Read { required: vec!["mir_export".to_owned()], optional: vec![], dirs: vec![] }
        }
        Some(export) => Read::checked(proof, export, name)?,
    };
    for file in &read.required {
        ensure!(inputs.contains_key(file), "build.json: `inputs` lacks {file}, which a `{status}` build reads");
    }
    for file in inputs.keys().filter(|file| !own.iter().any(|(path, _)| path == *file)) {
        ensure!(read.allows(file), "build.json: `inputs` names {file}, which a `{status}` build does not read");
    }
    Ok(())
}

/// What a build reads besides the program's own files, by path relative to the program's directory.
struct Read {
    required: Vec<String>,
    optional: Vec<String>,
    /// Directories of which it reads every file.
    dirs: Vec<String>,
}

impl Read {
    /// A checked build's: the export step's outputs, the items' crate, and what makes Bazel export it. A standalone
    /// project's own manifest stands for the BUILD.bazel generated from it. A library's follows from its name alone, so
    /// its digest is recorded.
    fn checked(proof: &Value, export: &Export, name: &str) -> Result<Read> {
        let target = proof["crate"]["target"].as_str().and_then(split_label);
        let (package, _) = target.context("`proof.crate.target` is not a target's label")?;
        let in_crate = |file: &str| relative(Path::new(package), &Path::new(export.package()).join(file));
        let mut required = vec!["mir_export".to_owned(), "crate_mir".to_owned(), in_crate("src/lib.rt")];
        if package == staged_package(name) {
            required.push(MANIFEST_FILE.to_owned());
        } else if package.starts_with(workspace::STAGED_PREFIX) {
            required.extend([MANIFEST_FILE.to_owned(), in_crate("BUILD.bazel")]);
        } else {
            required.extend(["BUILD.bazel".to_owned(), in_crate("BUILD.bazel")]);
        }
        Ok(Read { required, optional: vec![], dirs: SOURCE_DIRS.map(in_crate).into() })
    }

    fn allows(&self, file: &str) -> bool {
        let in_dir = |dir: &String| {
            let path = file.strip_prefix(dir.as_str()).and_then(|rest| rest.strip_prefix('/'));
            path.is_some_and(|p| p.split('/').all(|part| !part.is_empty() && !is_ignored_entry(OsStr::new(part))))
        };
        self.required.iter().chain(&self.optional).any(|f| f == file) || self.dirs.iter().any(in_dir)
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::mir::export;

    #[test]
    fn a_standalone_project_reads_its_own_crate_and_manifest() {
        let text = include_str!("../../../tests/fixtures/lang/real-batch_lib.txt")
            .replace("//examples/batch_lib:batch_lib", "//gen/project/batch_lib:batch_lib");
        let export = export::parse(&text).unwrap();
        let read =
            Read::checked(&json!({ "crate": { "target": "//gen/project/batch_lib:evm" } }), &export, "batch_lib")
                .unwrap();
        assert_eq!(read.required, ["mir_export", "crate_mir", "src/lib.rt", "barchan.json"]);
        for file in ["src/a/b.rt", "specs/a.antt", "lemmas/a.antt", "proofs/a.antt"] {
            assert!(read.allows(file), "{file}");
        }
        for file in ["BUILD.bazel", "notes.txt", "src", "src/", "src/.hidden", "src/a~", "srcs/a.rt", "../app/src/a.rt"]
        {
            assert!(!read.allows(file), "{file}");
        }
    }

    #[test]
    fn a_member_reads_its_library_and_the_build_file_generated_for_it() {
        let text = include_str!("../../../tests/fixtures/lang/real-batch_lib.txt")
            .replace("//examples/batch_lib:batch_lib", "//gen/workspace/libs/batch_lib:batch_lib");
        let export = export::parse(&text).unwrap();
        let proof = json!({ "crate": { "target": "//gen/workspace/apps/gate:evm" } });
        let read = Read::checked(&proof, &export, "gate").unwrap();
        let library = ["../../libs/batch_lib/src/lib.rt", "../../libs/batch_lib/BUILD.bazel"];
        assert_eq!(read.required, ["mir_export", "crate_mir", library[0], "barchan.json", library[1]]);
        assert!(read.allows("../../libs/batch_lib/proofs/a.antt"));
        for file in ["src/lib.rt", "BUILD.bazel", "../../libs/other/src/lib.rt"] {
            assert!(!read.allows(file), "{file}");
        }
    }
}

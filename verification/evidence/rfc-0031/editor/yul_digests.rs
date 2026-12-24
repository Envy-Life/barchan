//! `compare-yul.sh` copies this file to `tests/` of two checkouts. It writes one line for each `.barchan` file and
//! profile: the digest of its Yul, or of the compiler's error.

mod common;
#[path = "common/lang.rs"]
mod lang;

use std::path::PathBuf;

use barchan::tools::solc::Profile;

#[test]
fn write_digests() {
    let mut files: Vec<PathBuf> = vec![];
    let mut dirs = ["rattle/examples", "compat", "tests"].map(common::repo).to_vec();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "barchan") {
                files.push(path);
            }
        }
    }
    files.sort();
    let digest = |text: &str| barchan::artifacts::sha256_hex(text.as_bytes());
    let mut lines = String::new();
    for file in &files {
        let name = file.strip_prefix(env!("CARGO_MANIFEST_DIR")).unwrap().display();
        for profile in [Profile::Default, Profile::Optimized] {
            let result = match lang::barchan_yul(file, None, profile) {
                Ok((object, yul)) => format!("{object} {}", digest(&yul)),
                Err(e) => format!("error {}", digest(&e.replace(env!("CARGO_MANIFEST_DIR"), ""))),
            };
            lines += &format!("{name} {profile:?} {result}\n");
        }
    }
    std::fs::write(std::env::var_os("DIGESTS").unwrap(), lines).unwrap();
}

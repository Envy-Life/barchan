//! RFC 0032: how long the compiler takes to lower a contract for solc's optimizer, against the lowering of the default
//! profile, which the optimized profile used before. solc optimizes in both cases.
//!
//! ```sh
//! eval "$(scripts/setup-toolchain.sh --env)"
//! cargo run --release --locked --example build-time [REPEATS]
//! ```
//!
//! It prints the median of each part. Rattle's proof of a crate and its export, which no profile changes, are left out:
//! the crates come from their saved exports.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use barchan::codegen;
use barchan::lang;
use barchan::mir::export;
use barchan::tools::solc::{self, Profile};
use barchan::wrapper::Wrapper;

/// Crates with their saved exports, then programs that need none.
const CRATES: [(&str, &str); 3] = [
    ("token", "tests/fixtures/token/real-token.txt"),
    ("pool", "tests/fixtures/pool/real-pool.txt"),
    ("vault", "tests/fixtures/vault/real-vault.txt"),
];
const PROGRAMS: [&str; 2] =
    ["rattle/examples/share_vault/contract.barchan", "rattle/examples/stake_ledger/contract.barchan"];

/// Lowers a source, whose Yul is for `profile`, to the name of its object and its Yul.
type Lower = Box<dyn Fn(Profile) -> Result<(String, String)>>;

fn crate_lowering(root: &Path, name: &str, mir: &str) -> Result<Lower> {
    let text = std::fs::read_to_string(root.join(mir))?;
    let dir = root.join("rattle/examples").join(name);
    Ok(Box::new(move |profile| {
        let export = export::parse(&text)?;
        let file = Wrapper::load(&dir)?.context("no CONTRACT")?;
        let (_, yul) = codegen::contract(&export, Some(&file.wrapper), profile)?;
        Ok((codegen::yul::object_name(&export.crate_name), yul))
    }))
}

fn program_lowering(root: &Path, file: &str) -> Lower {
    let path = root.join(file);
    Box::new(move |profile| {
        let program = lang::check::check(&lang::load::load(&path)?)?;
        Ok((lang::yul::object(&program), lang::yul::generate(&program, None, profile)?))
    })
}

fn median(mut times: Vec<Duration>) -> f64 {
    times.sort();
    times[times.len() / 2].as_secs_f64() * 1000.0
}

fn main() -> Result<()> {
    let repeats: usize = std::env::args().nth(1).map_or(Ok(21), |n| n.parse()).context("REPEATS is a number")?;
    let solc = PathBuf::from(std::env::var_os("BARCHAN_SOLC").context("BARCHAN_SOLC is not set")?);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut sources = vec![];
    for (name, mir) in CRATES {
        sources.push((format!("`{name}` crate"), crate_lowering(root, name, mir)?));
    }
    sources.extend(PROGRAMS.map(|file| (format!("`{file}`"), program_lowering(root, file))));

    println!("Milliseconds, median of {repeats}, before → after\n");
    println!("| Source | Lowering | solc | Together | Yul bytes |\n| --- | ---: | ---: | ---: | ---: |");
    for (label, lower) in &sources {
        // For each lowering: its times, solc's, their sums, and the length of the Yul.
        let mut runs = [Profile::Default, Profile::Optimized].map(|p| (p, vec![], vec![], vec![], 0));
        // The two alternate, so other work on the machine slows both.
        for _ in 0..repeats {
            for (profile, lowering, compiling, both, length) in &mut runs {
                let start = Instant::now();
                let (object, yul) = lower(*profile)?;
                let lowered = start.elapsed();
                solc::compile(&solc, "contract.yul", &object, &yul, Profile::Optimized)?;
                let done = start.elapsed();
                lowering.push(lowered);
                compiling.push(done - lowered);
                both.push(done);
                *length = yul.len();
            }
        }
        let [before, after] = runs.map(|(_, a, b, c, length)| ([a, b, c].map(median), length));
        let cells: Vec<String> = (0..3).map(|i| format!("{:.1} → {:.1}", before.0[i], after.0[i])).collect();
        println!("| {label} | {} | {} → {} |", cells.join(" | "), before.1, after.1);
    }
    Ok(())
}

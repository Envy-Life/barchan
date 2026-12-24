//! Helpers for the RFC 0030 acceptance tests: compiling both languages, reading results and choosing fresh inputs.
#![allow(dead_code)]

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use num_bigint::BigUint;
use serde_json::{Value, json};

use barchan::lang;
use barchan::lang::ir::Program;
use barchan::lang::source::{SourceFile, Sources};
use barchan::mir::export::Export;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::{self, Compiled, Profile};
use barchan::word::to_word;

/// Checks the program in `files`, each `(path, text)` and the root first. `Err` holds the whole diagnostic.
pub fn check_files(files: &[(&str, &str)]) -> Result<Program, String> {
    let files = files.iter().map(|(path, text)| SourceFile { path: (*path).to_owned(), text: (*text).to_owned() });
    let sources = Sources { files: files.collect(), aliases: vec![] };
    let loaded = lang::load::from_sources(sources).map_err(|e| format!("{e:#}"))?;
    lang::check::check(&loaded).map_err(|e| e.to_string())
}

/// Checks a program of one file.
pub fn checked(source: &str) -> Result<Program, String> {
    check_files(&[("contract.barchan", source)])
}

/// A program of one file, which must be accepted.
pub fn program(source: &str) -> Program {
    checked(source).unwrap_or_else(|e| panic!("{e}\n{source}"))
}

/// Compiles the program whose root file is `root`. `Err` holds the whole diagnostic.
pub fn compile_barchan(
    solc: &Path,
    root: &Path,
    export: Option<&Export>,
    profile: Profile,
) -> Result<Compiled, String> {
    let (object, yul) = barchan_yul(root, export, profile)?;
    solc::compile(solc, &format!("{object}.yul"), &object, &yul, profile).map_err(|e| format!("{e:#}"))
}

/// The object name and Yul, for `profile`, of the program whose root file is `root`.
pub fn barchan_yul(root: &Path, export: Option<&Export>, profile: Profile) -> Result<(String, String), String> {
    let loaded = lang::load::load(root).map_err(|e| format!("{e:#}"))?;
    let program = lang::check::check(&loaded).map_err(|e| e.to_string())?;
    let yul = lang::yul::generate(&program, export, profile).map_err(|e| format!("{e:#}"))?;
    Ok((lang::yul::object(&program), yul))
}

/// Compiles Solidity `(file name, text)` sources and returns the named contracts, each `(file name, contract)`.
/// Unlike `solc::compile_solidity`, the files may import each other and define several contracts.
pub fn compile_solidity(
    solc: &Path,
    sources: &[(String, String)],
    contracts: &[(&str, &str)],
    profile: Profile,
) -> Result<Vec<Compiled>, String> {
    let files: serde_json::Map<String, Value> =
        sources.iter().map(|(name, text)| (name.clone(), json!({ "content": text }))).collect();
    let input = json!({
        "language": "Solidity",
        "sources": files,
        "settings": {
            "evmVersion": solc::EVM_VERSION,
            "optimizer": profile.optimizer(),
            "outputSelection": { "*": { "*": [
                "evm.bytecode.object", "evm.deployedBytecode.object", "evm.deployedBytecode.immutableReferences",
            ] } },
        },
    });
    solc::check_version(solc).map_err(|e| format!("{e:#}"))?;
    let mut child = Command::new(solc)
        .arg("--standard-json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // solc reads all of its input before it writes, so this cannot deadlock.
    child.stdin.take().unwrap().write_all(input.to_string().as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "solc: {}", String::from_utf8_lossy(&out.stderr));
    let output: Value = serde_json::from_slice(&out.stdout).unwrap();
    let errors: Vec<&str> = output["errors"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| e["severity"] == "error")
        .map(|e| e["formattedMessage"].as_str().unwrap())
        .collect();
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    let code = |evm: &Value, key: &str| hex::decode(evm[key]["object"].as_str().unwrap()).unwrap();
    Ok(contracts
        .iter()
        .map(|(file, name)| {
            let evm = &output["contracts"][*file][*name]["evm"];
            assert!(!evm.is_null(), "solc built no {name} in {file}");
            let runtime = code(evm, "deployedBytecode");
            let immutables =
                solc::immutable_references(&evm["deployedBytecode"]["immutableReferences"], &runtime).unwrap();
            Compiled { creation: code(evm, "bytecode"), runtime, immutables }
        })
        .collect())
}

/// The strict encoding of a tuple, by the ABI specification. Each part is its own encoding, and whether it is dynamic.
pub fn abi_tuple(parts: &[(bool, Vec<u8>)]) -> Vec<u8> {
    let mut at: usize = parts.iter().map(|(dynamic, part)| if *dynamic { 32 } else { part.len() }).sum();
    let (mut head, mut tail) = (vec![], vec![]);
    for (dynamic, part) in parts {
        if *dynamic {
            head.extend(to_word(&BigUint::from(at)));
            at += part.len();
            tail.extend(part);
        } else {
            head.extend(part);
        }
    }
    [head, tail].concat()
}

/// Runs `script` `count` times in parallel, each with a seed of its own.
pub fn seeded<T: Send>(test: &str, count: usize, script: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let mut rng = Rng::fresh(test);
    let seeds: Vec<u64> = (0..count).map(|_| rng.next()).collect();
    parallel(count, |i| script(seeds[i]))
}

/// Runs `job` on every index below `count` on all processors, and returns the results in order.
pub fn parallel<T: Send>(count: usize, job: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(count.max(1));
    let mut done: Vec<(usize, T)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut mine = vec![];
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= count {
                            return mine;
                        }
                        mine.push((i, job(i)));
                    }
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, t)| t).collect()
}

/// How a call must end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expect {
    /// The exact return data.
    Returns(Vec<u8>),
    /// A revert with no data: `require`, `revert` and malformed calldata.
    Rejects,
    /// A revert with `Panic(uint256)` and this code.
    Panics(u8),
}

impl Expect {
    /// The outcome with the exact bytes this expects.
    pub fn outcome(&self) -> Outcome {
        match self {
            Expect::Returns(data) => Outcome::Returned(data.clone()),
            Expect::Rejects => Outcome::Reverted(vec![]),
            Expect::Panics(code) => Outcome::Reverted(panic_data(*code)),
        }
    }
}

/// The revert data of `Panic(uint256)` with `code`. The selector is the first four bytes of the signature's hash, as
/// the Solidity documentation gives it.
pub fn panic_data(code: u8) -> Vec<u8> {
    [&[0x4e, 0x48, 0x7b, 0x71][..], &[0; 31], &[code]].concat()
}

/// An outcome with its data in hex, for messages.
pub fn show(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Returned(d) => format!("returned 0x{}", hex::encode(d)),
        Outcome::Reverted(d) => format!("reverted 0x{}", hex::encode(d)),
    }
}

/// Gives an account the code `runtime`, of any length. solc without its optimizer passes the limit for a contract
/// with every kind of field, in either language.
pub fn install(node: &Node, account: usize, runtime: &[u8]) -> String {
    let address = format!("0x{:040x}", 0xc0de_0000 + account);
    let params = serde_json::json!([address, format!("0x{}", hex::encode(runtime))]);
    let request = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "anvil_setCode", "params": params});
    let post = ureq::post(node.url()).set("Content-Type", "application/json");
    let reply = post.send_string(&request.to_string()).unwrap().into_string().unwrap();
    assert!(!reply.contains("\"error\""), "{reply}");
    address
}

/// SplitMix64: reproducible, and good enough to choose inputs.
pub struct Rng(u64);

impl Rng {
    /// Starts from `BARCHAN_TEST_SEED`, or from the clock. Prints the seed, so that a failure can be replayed.
    pub fn fresh(what: &str) -> Rng {
        let seed = match std::env::var("BARCHAN_TEST_SEED") {
            Ok(text) => text.parse().expect("BARCHAN_TEST_SEED is a decimal u64"),
            Err(_) => SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos() as u64,
        };
        println!("{what}: BARCHAN_TEST_SEED={seed}");
        Rng(seed)
    }

    pub fn seeded(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len())]
    }

    /// A uniform number of `bits` bits, a multiple of 8.
    pub fn bits(&mut self, bits: usize) -> BigUint {
        let bytes: Vec<u8> = (0..bits / 8).map(|_| self.next() as u8).collect();
        BigUint::from_bytes_be(&bytes)
    }
}

/// Copies the `rattle/examples` directories `names` into `to`, side by side, so that their imports still resolve.
pub fn copy_examples(names: &[&str], to: &Path) -> PathBuf {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples");
    for name in names {
        std::fs::create_dir_all(to.join(name)).unwrap();
        for entry in std::fs::read_dir(from.join(name)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "barchan") {
                std::fs::copy(&path, to.join(name).join(path.file_name().unwrap())).unwrap();
            }
        }
    }
    to.to_owned()
}

/// Replaces `from`, which must occur exactly once in `file`, by `to`.
pub fn edit(file: &Path, from: &str, to: &str) {
    let text = std::fs::read_to_string(file).unwrap();
    assert_eq!(text.matches(from).count(), 1, "`{from}` must occur once in {}", file.display());
    std::fs::write(file, text.replacen(from, to, 1)).unwrap();
}

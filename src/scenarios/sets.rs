//! RFC 0018: a crate's `SETS` file, which says where `rattle-evm test` finds each artifact set that the crate's
//! multi-contract `SCENARIOS` names.
//!
//! A pool's scenarios deploy the pool and the tokens it trades, so testing the pool crate needs the tokens'
//! artifacts as well. Besides blank lines and `#` comments, each line is one of:
//!
//! ```text
//! set <name> this                          the crate under test, under its own ORACLE
//! set <name> crate <dir>                   another Rattle crate, built and proved like the one under test
//! set <name> solidity <file.sol> <ORACLE>  a hand-written contract, such as a misbehaving test token
//! ```
//!
//! Paths are relative to the crate's directory. Exactly one set is `this`. Every set must be named by a
//! `contract` line of `SCENARIOS`, and every such set must be listed here, so neither file can go stale.

use std::path::PathBuf;

use anyhow::{Result, bail};

/// The file's name, beside the crate's `BUILD.bazel`.
pub const FILE: &str = "SETS";

/// Where the artifacts of one set come from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SetSource {
    /// The crate under test.
    This,
    /// Another crate's directory, relative to the crate under test.
    Crate(PathBuf),
    /// A Solidity file with one contract, and the `ORACLE` of what it deploys, both relative to the crate.
    Solidity { source: PathBuf, oracle: PathBuf },
}

/// A parsed `SETS` file: each set's name and source, in file order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sets(pub Vec<(String, SetSource)>);

impl Sets {
    /// Parses the file. Errors name the line.
    pub fn parse(text: &str) -> Result<Sets> {
        let mut sets: Vec<(String, SetSource)> = vec![];
        for (i, line) in text.lines().enumerate() {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let words: Vec<&str> = line.split(' ').collect();
            let (name, source) = match words.as_slice() {
                ["set", name, "this"] => (*name, SetSource::This),
                ["set", name, "crate", dir] => (*name, SetSource::Crate(dir.into())),
                ["set", name, "solidity", source, oracle] => {
                    (*name, SetSource::Solidity { source: source.into(), oracle: oracle.into() })
                }
                _ => bail!(
                    "{FILE} line {}: expected `set <name> this`, `set <name> crate <dir>` or \
                     `set <name> solidity <file> <ORACLE>`, found `{line}`",
                    i + 1
                ),
            };
            if sets.iter().any(|(n, _)| n == name) {
                bail!("{FILE} line {}: set `{name}` is listed twice", i + 1);
            }
            sets.push((name.to_owned(), source));
        }
        let this = sets.iter().filter(|(_, s)| *s == SetSource::This).count();
        if this != 1 {
            bail!("{FILE} must list exactly one set as `this`, the crate under test; it lists {this}");
        }
        Ok(Sets(sets))
    }

    /// Checks that the sets are exactly those that `named`, the sets of a `SCENARIOS` file's contracts, use.
    pub fn check_named<'a>(&self, named: impl IntoIterator<Item = &'a str>) -> Result<()> {
        let named: Vec<&str> = named.into_iter().collect();
        if let Some(missing) = named.iter().find(|n| !self.0.iter().any(|(s, _)| s == *n)) {
            bail!("SCENARIOS deploys set `{missing}`, which {FILE} does not list");
        }
        if let Some((unused, _)) = self.0.iter().find(|(s, _)| !named.contains(&s.as_str())) {
            bail!("{FILE} lists set `{unused}`, which no `contract` line of SCENARIOS deploys");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_line_names_a_source() {
        let text = "# sets\nset pool this\n\nset token crate ../token\nset double solidity d.sol d.ORACLE\n";
        let sets = Sets::parse(text).unwrap();
        assert_eq!(
            sets.0,
            [
                ("pool".to_owned(), SetSource::This),
                ("token".to_owned(), SetSource::Crate("../token".into())),
                ("double".to_owned(), SetSource::Solidity { source: "d.sol".into(), oracle: "d.ORACLE".into() }),
            ]
        );
        sets.check_named(["token", "pool", "double", "pool"]).unwrap();
        let err = format!("{:#}", sets.check_named(["pool", "token", "double", "token_alt"]).unwrap_err());
        assert!(err.contains("set `token_alt`, which SETS does not list"), "{err}");
        let err = format!("{:#}", sets.check_named(["pool", "token"]).unwrap_err());
        assert!(err.contains("lists set `double`, which no `contract` line"), "{err}");
    }

    #[test]
    fn malformed_files_are_rejected() {
        for (text, needle) in [
            ("set pool this\nset pool crate ../pool\n", "line 2: set `pool` is listed twice"),
            ("set pool crate ../pool\n", "exactly one set as `this`"),
            ("set a this\nset b this\n", "it lists 2"),
            ("set pool this\nset token ../token\n", "line 2: expected `set <name> this`"),
            ("set pool this extra\n", "line 1: expected"),
        ] {
            let err = format!("{:#}", Sets::parse(text).unwrap_err());
            assert!(err.contains(needle), "{text}: {err}");
        }
    }
}

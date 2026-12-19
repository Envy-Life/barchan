//! An example's independent oracle, from its `ORACLE` file.
//!
//! It is deliberately separate from the translator's interpreter, so a mistake in one does not hide in both.
//! Each line is `<function> add <K>`: the function returns `x + K` where that fits in its result type and is
//! undefined (the contract must revert) elsewhere.

use anyhow::{Result, anyhow, bail};

use crate::mir::export::decimal;

/// Each named function's expected behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Oracle {
    entries: Vec<(String, u128)>,
}

impl Oracle {
    pub fn parse(text: &str) -> Result<Oracle> {
        let mut entries: Vec<(String, u128)> = vec![];
        for (i, line) in text.lines().enumerate() {
            let bad = || anyhow!("ORACLE line {}: expected `<function> add <K>`, found `{line}`", i + 1);
            let words: Vec<&str> = line.split(' ').collect();
            let [name, "add", k] = words.as_slice() else { return Err(bad()) };
            let k = decimal(k).map_err(|_| bad())?;
            if entries.iter().any(|(n, _)| n == name) {
                bail!("ORACLE line {}: `{name}` is listed twice", i + 1);
            }
            entries.push(((*name).to_owned(), k));
        }
        if entries.is_empty() {
            bail!("ORACLE lists no functions");
        }
        Ok(Oracle { entries })
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.entries.iter().map(|(n, _)| n.as_str())
    }

    /// What `function(x)` returns for a result type whose largest value is `max`, or `None` where it is
    /// undefined. `None` also for a function the oracle doesn't list.
    pub fn eval(&self, function: &str, max: u128, x: u128) -> Option<u128> {
        let (_, k) = self.entries.iter().find(|(n, _)| n == function)?;
        x.checked_add(*k).filter(|y| *y <= max)
    }

    pub fn lists(&self, function: &str) -> bool {
        self.entries.iter().any(|(n, _)| n == function)
    }
}

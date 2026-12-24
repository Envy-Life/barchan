//! Source locations of Solidity frames, from the compiler output that Forge puts in its dump.
//!
//! Forge matched each account to a contract by its own means, and the dump holds no bytecode to check that with.
//! So these locations are Forge's word, and a report says so.

use std::collections::HashMap;

use anyhow::{Context, Result};
use serde::Deserialize;

use super::op::is_create;
use super::report::Place;
use super::trace::Frame;
use super::word::small;
use crate::lang::ir::REASON_SELECTOR;

/// `CheatcodeError(string)`, with which Forge's own cheatcodes revert.
const CHEATCODE_ERROR: [u8; 4] = [0xee, 0xaa, 0x9e, 0x6f];

/// What a dump holds of the contracts that Forge compiled.
#[derive(Deserialize)]
pub struct Contracts {
    identified_contracts: HashMap<String, String>,
    sources: Compiled,
}

#[derive(Deserialize)]
struct Compiled {
    /// By build, then by the file's number in it.
    sources_by_id: HashMap<String, HashMap<String, Source>>,
    artifacts_by_name: HashMap<String, Vec<Unit>>,
}

#[derive(Deserialize)]
struct Source {
    source: String,
    path: String,
}

/// One compiled contract. Forge writes `null` maps for an interface.
#[derive(Deserialize)]
struct Unit {
    source_map: Option<Vec<Element>>,
    source_map_runtime: Option<Vec<Element>>,
    pc_ic_map: Option<HashMap<String, usize>>,
    pc_ic_map_runtime: Option<HashMap<String, usize>>,
    build_id: String,
}

#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
struct Element {
    offset: i64,
    length: i64,
    index: Option<i64>,
}

/// A place in a Solidity file, with what tells it from others.
pub struct Found {
    /// For the report.
    pub place: Place,
    file: (String, i64),
    range: (i64, i64),
}

impl Found {
    /// Whether the two are the same expression, or one holds the other.
    pub fn overlaps(&self, other: &Found) -> bool {
        let holds = |a: (i64, i64), b: (i64, i64)| a.0 <= b.0 && b.0.saturating_add(b.1) <= a.0.saturating_add(a.1);
        self.file == other.file && (holds(self.range, other.range) || holds(other.range, self.range))
    }
}

impl Contracts {
    /// Reads the dump's `contracts`.
    pub fn read(value: serde_json::Value) -> Result<Contracts> {
        serde_json::from_value(value).context("the dump's `contracts` is not what Forge 1.5 writes")
    }

    /// The contract Forge takes `frame`'s account for.
    pub fn name(&self, frame: &Frame) -> Option<&str> {
        // Forge may qualify the name with its file.
        let of = |(address, name): (&String, &String)| {
            address
                .eq_ignore_ascii_case(&frame.code_address)
                .then(|| name.rsplit(':').next().unwrap_or(name).to_owned())
        };
        let name = self.identified_contracts.iter().find_map(of)?;
        self.sources.artifacts_by_name.get_key_value(&name).map(|(k, _)| k.as_str())
    }

    /// Where `frame` was at step `step`: that instruction's source, or that of the nearest one before it that
    /// has any, since solc gives its own code none.
    pub fn locate(&self, frame: &Frame, step: usize) -> Option<Found> {
        let name = self.name(frame)?;
        let created = is_create(frame.kind);
        let mut found: Option<Found> = None;
        for unit in &self.sources.artifacts_by_name[name] {
            let (map, ics) = if created {
                (&unit.source_map, &unit.pc_ic_map)
            } else {
                (&unit.source_map_runtime, &unit.pc_ic_map_runtime)
            };
            let (Some(map), Some(ics)) = (map, ics) else { continue };
            // A build whose instructions lie elsewhere is not the one that ran.
            let Some(ran) = frame.steps.iter().map(|s| ics.get(&s.pc.to_string())).collect::<Option<Vec<_>>>() else {
                continue;
            };
            let located = ran[..=step].iter().rev().enumerate().find_map(|(back, ic)| {
                let e = *map.get(**ic)?;
                let index = e.index.filter(|i| *i >= 0)?;
                let source = self.sources.sources_by_id.get(&unit.build_id)?.get(&index.to_string())?;
                Some((back, e, index, source))
            });
            let Some((back, e, index, source)) = located else { continue };
            let (start, length) = (usize::try_from(e.offset).ok()?, usize::try_from(e.length).ok()?);
            let mut place = Place::of_text(&source.path, &source.source, start, length, "solidity")?;
            if back > 0 {
                place.note = Some("the last source position before code that solc generated".to_owned());
            }
            let new = Found { place, file: (source.path.clone(), index), range: (e.offset, e.length) };
            match &found {
                // Two contracts of one name that disagree leave no answer.
                Some(f) if f.file.0 != new.file.0 || f.range != new.range => return None,
                _ => found = Some(new),
            }
        }
        found
    }
}

/// The message in an error of Forge's own: `Error(string)`, its cheatcode error, or a string and nothing else.
pub fn message(data: &[u8]) -> Option<String> {
    let body = data.strip_prefix(&REASON_SELECTOR).or_else(|| data.strip_prefix(&CHEATCODE_ERROR)).unwrap_or(data);
    let word = |at: usize| small(body.get(at..at + 32)?.try_into().expect("32 bytes"));
    let length = word(32).filter(|_| word(0) == Some(32))?;
    String::from_utf8(body.get(64..64_usize.checked_add(length)?)?.to_vec()).ok()
}

/// The message in `Error(string)`, or in Forge's cheatcode error.
pub fn reason(data: &[u8]) -> Option<String> {
    message(data).filter(|_| data.starts_with(&REASON_SELECTOR) || data.starts_with(&CHEATCODE_ERROR))
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::super::trace::from_forge;
    use super::*;

    #[test]
    fn a_range_outside_its_file_is_no_place() {
        let chunk = json!([{ "address": "0xaa", "kind": "CALL", "calldata": "0x", "steps": [
            { "pc": 0, "op": 0xfd, "stack": ["0x0", "0x0"], "memory": "0x", "immediate_bytes": null },
        ] }]);
        let trace = from_forge(&serde_json::from_value::<Vec<_>>(chunk).unwrap()).unwrap();
        let at = |offset: i64, length: i64| {
            let unit = json!({
                "source_map": null, "pc_ic_map": null, "build_id": "b", "pc_ic_map_runtime": { "0": 0 },
                "source_map_runtime": [{ "offset": offset, "length": length, "index": 0 }],
            });
            let contracts = json!({
                "identified_contracts": { "0xAA": "T" },
                "sources": {
                    "sources_by_id": { "b": { "0": { "source": "one\ntwo\n", "path": "T.sol" } } },
                    "artifacts_by_name": { "T": [unit] },
                },
            });
            Contracts::read(contracts).unwrap().locate(&trace.frames[0], 0).map(|f| (f.place.line, f.place.column))
        };
        assert_eq!(at(4, 3), Some((2, 1)));
        assert_eq!(at(4, 4), Some((2, 1)), "to the end of the file");
        for (offset, length) in [(4, 5), (9, 0), (i64::MAX, i64::MAX), (0, i64::MAX), (-1, 1), (1, -1)] {
            assert_eq!(at(offset, length), None, "{offset} {length}");
        }
    }
}

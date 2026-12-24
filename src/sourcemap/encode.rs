//! Solidity's compressed source-map text: one `start:length:source:jump:modifier` entry per instruction, joined
//! by `;`, where a field equal to the previous entry's is left empty and trailing empty fields are dropped.
//! <https://docs.soliditylang.org/en/v0.8.30/internals/source_mappings.html>

use anyhow::{Context, Result, bail, ensure};

/// One instruction's entry, decompressed. `source` is -1 where no source applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Entry {
    pub start: i64,
    pub length: i64,
    pub source: i64,
    pub jump: Jump,
}

impl Entry {
    /// The range of an instruction that no source produced.
    pub fn nowhere(jump: Jump) -> Entry {
        Entry { start: -1, length: -1, source: -1, jump }
    }
}

/// Whether a jump enters a function, returns from one, or does neither.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Jump {
    Into,
    Out,
    Regular,
}

impl Jump {
    fn letter(self) -> &'static str {
        match self {
            Jump::Into => "i",
            Jump::Out => "o",
            Jump::Regular => "-",
        }
    }
}

/// Decompresses `text`. The empty text has no entries.
pub fn decode(text: &str) -> Result<Vec<Entry>> {
    if text.is_empty() {
        return Ok(vec![]);
    }
    let mut at = Entry { start: 0, length: 0, source: 0, jump: Jump::Regular };
    text.split(';')
        .enumerate()
        .map(|(i, entry)| {
            let fields: Vec<&str> = entry.split(':').collect();
            ensure!(fields.len() <= 5, "source map entry {i} has {} fields", fields.len());
            for (field, slot) in fields.iter().zip([&mut at.start, &mut at.length, &mut at.source]) {
                if !field.is_empty() {
                    *slot = field.parse().with_context(|| format!("source map entry {i}: `{field}`"))?;
                }
            }
            match fields.get(3).copied().unwrap_or_default() {
                "" => {}
                "i" => at.jump = Jump::Into,
                "o" => at.jump = Jump::Out,
                "-" => at.jump = Jump::Regular,
                other => bail!("source map entry {i}: jump `{other}`"),
            }
            Ok(at)
        })
        .collect()
}

/// Compresses `entries`. The modifier depth is always 0: neither Yul nor Rattle has modifiers.
pub fn encode(entries: &[Entry]) -> String {
    let mut previous: Option<[String; 5]> = None;
    let mut out = vec![];
    for e in entries {
        let fields = [
            e.start.to_string(),
            e.length.to_string(),
            e.source.to_string(),
            e.jump.letter().to_owned(),
            "0".to_owned(),
        ];
        let shown: Vec<&str> = (0..5)
            .map(|k| match &previous {
                Some(p) if p[k] == fields[k] => "",
                _ => fields[k].as_str(),
            })
            .collect();
        out.push(shown.join(":").trim_end_matches(':').to_owned());
        previous = Some(fields);
    }
    out.join(";")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(start: i64, length: i64, source: i64, jump: Jump) -> Entry {
        Entry { start, length, source, jump }
    }

    /// The Solidity documentation's own example: these two spell the same map.
    #[test]
    fn the_documented_example_decompresses() {
        let long = decode("1:2:1;1:9:1;2:1:2;2:1:2;2:1:2").unwrap();
        assert_eq!(decode("1:2:1;:9;2:1:2;;").unwrap(), long);
        assert_eq!(long[1], entry(1, 9, 1, Jump::Regular));
        assert_eq!(long[4], entry(2, 1, 2, Jump::Regular));
    }

    #[test]
    fn compression_matches_hand_written_text() {
        let entries = [
            entry(10, 4, 0, Jump::Regular),
            entry(10, 4, 0, Jump::Into),
            entry(10, 4, 0, Jump::Into),
            entry(12, 4, 0, Jump::Regular),
            Entry::nowhere(Jump::Out),
        ];
        let text = "10:4:0:-:0;:::i;;12:::-;-1:-1:-1:o";
        assert_eq!(encode(&entries), text);
        assert_eq!(decode(text).unwrap(), entries);
        assert_eq!((encode(&[]), decode("").unwrap()), (String::new(), vec![]));
    }

    #[test]
    fn malformed_entries_are_rejected() {
        for text in ["x", "1:2:0:q", "1:2:0:-:0:9", "1:2;:9.5"] {
            assert!(decode(text).is_err(), "{text}");
        }
    }
}

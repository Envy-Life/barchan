//! The text an editor sees: open documents, saved or not, over the files on disk.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::syntax::{LineIndex, Span};

/// One open document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Document {
    /// The URI as the client spells it, which every reply about the document repeats.
    pub uri: String,
    pub version: i64,
    pub text: String,
}

/// Open documents by their path on disk.
#[derive(Debug, Default)]
pub struct Files {
    pub open: BTreeMap<PathBuf, Document>,
}

impl Files {
    /// The document's text if it is open, or the file's.
    pub fn text(&self, path: &Path) -> Option<String> {
        match self.open.get(path) {
            Some(document) => Some(document.text.clone()),
            None => fs::read_to_string(path).ok(),
        }
    }

    pub fn uri(&self, path: &Path) -> String {
        self.open.get(path).map_or_else(|| path_to_uri(path), |d| d.uri.clone())
    }

    /// An LSP `Location` of `span` in `text`, the text at `path`.
    pub fn location(&self, path: &Path, text: &str, span: Span) -> Value {
        json!({ "uri": self.uri(path), "range": range(&LineIndex::new(text), span) })
    }
}

/// An LSP `Range`: 0-based lines and UTF-16 columns.
pub fn range(index: &LineIndex, span: Span) -> Value {
    let position = |offset| {
        let (line, character) = index.utf16_position(offset);
        json!({ "line": line, "character": character })
    };
    json!({ "start": position(span.start), "end": position(span.end) })
}

/// The byte offset of an LSP `Position`, clamped to its line's end. `None` past the last line.
pub fn offset(text: &str, position: &Value) -> Option<usize> {
    let part = |name: &str| position[name].as_u64().and_then(|n| usize::try_from(n).ok());
    LineIndex::new(text).offset_utf16(part("line")?, part("character")?)
}

/// Applies one `contentChanges` entry, which replaces a range or the whole text.
pub fn edit(text: &mut String, change: &Value) -> Result<()> {
    let new = change["text"].as_str().context("a change has no text")?;
    // Some clients spell out the absent range.
    let Some(range) = change.get("range").filter(|range| !range.is_null()) else {
        *text = new.to_owned();
        return Ok(());
    };
    let start = offset(text, &range["start"]).context("a change starts outside the document")?;
    let end = offset(text, &range["end"]).context("a change ends outside the document")?;
    if start > end {
        bail!("a change ends before it starts");
    }
    text.replace_range(start..end, new);
    Ok(())
}

/// The path of a `file:` URI. The parent is resolved, so one file has one path however it was reached.
pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let encoded = uri.strip_prefix("file://")?;
    // A host such as `localhost` may precede the path.
    let encoded = &encoded[encoded.find('/')?..];
    let mut bytes = vec![];
    let mut rest = encoded.as_bytes();
    while let [first, tail @ ..] = rest {
        let escaped = (*first == b'%').then(|| tail.get(..2)).flatten();
        match escaped.and_then(|hex| u8::from_str_radix(std::str::from_utf8(hex).ok()?, 16).ok()) {
            Some(byte) => {
                bytes.push(byte);
                rest = &tail[2..];
            }
            None => {
                bytes.push(*first);
                rest = tail;
            }
        }
    }
    let path = PathBuf::from(String::from_utf8(bytes).ok()?);
    let parent = path.parent()?.canonicalize().ok();
    Some(match parent {
        Some(parent) => parent.join(path.file_name()?),
        None => path,
    })
}

pub fn path_to_uri(path: &Path) -> String {
    let mut out = "file://".to_owned();
    for byte in path.to_string_lossy().bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'/' | b'-' | b'.' | b'_' | b'~' => out.push(byte.into()),
            _ => out.push_str(&format!("%{byte:02X}")),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `≡` is one UTF-16 unit and three bytes; `𝔸` is two units and four bytes.
    #[test]
    fn edits_and_ranges_count_utf16_units() {
        let mut text = "a ≡ 𝔸 b\nc".to_owned();
        let at = |line: u32, character: u32| json!({ "line": line, "character": character });
        edit(&mut text, &json!({ "range": { "start": at(0, 7), "end": at(0, 8) }, "text": "xy" })).unwrap();
        assert_eq!(text, "a ≡ 𝔸 xy\nc");
        let span = Span::new(text.find("xy").unwrap(), text.find('\n').unwrap());
        assert_eq!(range(&LineIndex::new(&text), span), json!({ "start": at(0, 7), "end": at(0, 9) }));
        // A column past the end means the end of the line.
        edit(&mut text, &json!({ "range": { "start": at(0, 99), "end": at(1, 0) }, "text": "" })).unwrap();
        assert_eq!(text, "a ≡ 𝔸 xyc");
        for bad in [
            json!({}),
            json!({ "range": { "start": at(5, 0), "end": at(5, 0) }, "text": "" }),
            json!({ "range": { "start": at(0, 2), "end": at(0, 1) }, "text": "" }),
        ] {
            assert!(edit(&mut text.clone(), &bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn uris_round_trip() {
        let path = Path::new("/no such dir/ü%20/a.rt");
        let uri = path_to_uri(path);
        assert_eq!(uri, "file:///no%20such%20dir/%C3%BC%2520/a.rt");
        assert_eq!(uri_to_path(&uri).as_deref(), Some(path));
        assert_eq!(uri_to_path("file://localhost/a%zz%2").as_deref(), Some(Path::new("/a%zz%2")));
        assert_eq!(uri_to_path("untitled:Untitled-1"), None);
    }
}

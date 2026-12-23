//! A crate's optional contract wrapper, from `EVM.json` beside its `BUILD.bazel`: a stored counter (RFC 0002),
//! a caller restriction (RFC 0003), or, in version 2, a contract plan (RFC 0010, `contract.rs`). RFC 0017's
//! `CONTRACT` (`declare.rs`) declares the same plan by name instead.
//!
//! Absence selects the pure ABI. A present file must parse exactly: one JSON object with no duplicate, extra
//! or missing fields, a known version and kind, and integer fields where integers are expected. A rejected
//! file never falls back to the pure ABI. Whether the configuration fits the exported functions is checked
//! by the wrapper's code generator.

use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use anyhow::{Context, Result, anyhow, bail};
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::{Value, json};

use crate::address::Address;
use crate::contract::{self, Plan};
use crate::declare;
use crate::diagnostics::KnownFailure;
use crate::lang;

/// The configuration's file name, in the crate's directory.
pub const FILE: &str = "EVM.json";
const VERSION: u64 = 1;
const STORED_COUNTER: &str = "stored-counter";
const CALLER: &str = "caller";

/// A parsed configuration and the `EVM.json` bytes that are published and digested.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrapperFile {
    pub wrapper: Wrapper,
    /// The `EVM.json` file's exact bytes, or the plan generated from `CONTRACT` (RFC 0017).
    pub bytes: Vec<u8>,
    /// The file read from the crate, which the source snapshot fingerprints.
    pub source: Source,
    /// That file's exact bytes.
    pub source_bytes: Vec<u8>,
}

/// Which file of the crate configures the wrapper.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// `EVM.json`, any version.
    Json,
    /// RFC 0017's `CONTRACT`, which declares a plan.
    Declared,
}

impl Source {
    /// Every source, in the order the snapshot lists them.
    pub const ALL: [Source; 2] = [Source::Json, Source::Declared];

    /// The file's name in the crate's directory.
    pub fn file_name(self) -> &'static str {
        match self {
            Source::Json => FILE,
            Source::Declared => declare::FILE,
        }
    }
}

/// A validated wrapper configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Wrapper {
    StoredCounter(StoredCounter),
    Caller(Caller),
    /// RFC 0010: a version 2 plan of endpoints over the exported items.
    Contract(Plan),
}

/// RFC 0002: a byte in one storage slot, read by `get()` and advanced by `increment()` through `step`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCounter {
    /// The name of the sole exported `u8 → u8` function that computes the next value.
    pub step: String,
    /// The storage slot. Only slot 0 is supported.
    pub slot: u64,
}

/// RFC 0003: a getter for the immediate caller, and `step` restricted to one fixed caller.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Caller {
    /// The name of the sole exported `u8 → u8` function that the restricted endpoint runs.
    pub step: String,
    /// The only caller the restricted endpoint admits. Never zero.
    pub allowed: Address,
}

impl WrapperFile {
    /// An `EVM.json` file's exact bytes, parsed.
    pub fn from_json(bytes: Vec<u8>) -> Result<WrapperFile> {
        let wrapper = Wrapper::parse(&bytes)?;
        Ok(WrapperFile { wrapper, source: Source::Json, source_bytes: bytes.clone(), bytes })
    }

    /// RFC 0017: the plan that declarations read from `path` describe, with the `EVM.json` published for it.
    pub fn from_declared(source_bytes: Vec<u8>, path: &Path) -> Result<WrapperFile> {
        let text = std::str::from_utf8(&source_bytes).with_context(|| format!("{} is not UTF-8", path.display()))?;
        let plan = declare::parse(text).with_context(|| format!("invalid declarations {}", path.display()))?;
        let mut bytes = serde_json::to_vec_pretty(&plan.file_json()).expect("a JSON value serializes");
        bytes.push(b'\n');
        // The published EVM.json must read back as the plan that is compiled.
        let wrapper = Wrapper::Contract(plan);
        let published = Wrapper::parse(&bytes)
            .with_context(|| format!("the {FILE} generated from {} does not parse", path.display()))?;
        if published != wrapper {
            bail!("the {FILE} generated from {} reads back as a different plan", path.display());
        }
        Ok(WrapperFile { wrapper, bytes, source: Source::Declared, source_bytes })
    }
}

impl Wrapper {
    /// Parses `EVM.json`. Errors name the offending field.
    pub fn parse(bytes: &[u8]) -> Result<Wrapper> {
        let text = std::str::from_utf8(bytes).context("not UTF-8")?;
        let Object(mut fields) = serde_json::from_str(text).context("not a single JSON object")?;
        let version = take(&mut fields, "version")?;
        if version.as_u64() == Some(contract::VERSION) {
            let kind = take(&mut fields, "kind")?;
            if matches!(kind.as_str(), Some(STORED_COUNTER | CALLER)) {
                bail!("field `version`: kind {kind} is version {VERSION}, not {version}");
            }
            if kind.as_str() != Some(contract::KIND) {
                bail!("field `kind`: version {} has only kind \"{}\", found {kind}", contract::VERSION, contract::KIND);
            }
            return Ok(Wrapper::Contract(Plan::parse_fields(fields)?));
        }
        if version.as_u64() != Some(VERSION) {
            bail!("field `version`: unsupported version {version}; expected {VERSION} or {}", contract::VERSION);
        }
        let kind = take(&mut fields, "kind")?;
        let wrapper = match kind.as_str() {
            Some(STORED_COUNTER) => {
                let step = take(&mut fields, "step")?;
                let step =
                    step.as_str().ok_or_else(|| anyhow!("field `step`: expected a function name, found {step}"))?;
                let slot = take(&mut fields, "slot")?;
                // serde_json reads `0.0`, `-0` and `1e0` as floats, so only a plain integer passes.
                let slot = slot
                    .as_u64()
                    .ok_or_else(|| anyhow!("field `slot`: expected a nonnegative integer, found {slot}"))?;
                if slot != 0 {
                    bail!("field `slot`: unsupported slot {slot}; only slot 0 is supported");
                }
                Wrapper::StoredCounter(StoredCounter { step: step.to_owned(), slot })
            }
            Some(CALLER) => {
                let step = take(&mut fields, "step")?;
                let step =
                    step.as_str().ok_or_else(|| anyhow!("field `step`: expected a function name, found {step}"))?;
                let allowed = take(&mut fields, "allowed")?;
                let text = allowed
                    .as_str()
                    .ok_or_else(|| anyhow!("field `allowed`: expected a quoted address, found {allowed}"))?;
                let allowed = Address::parse(text).context("field `allowed`")?;
                if allowed == Address::ZERO {
                    bail!("field `allowed`: the zero address is not a caller");
                }
                Wrapper::Caller(Caller { step: step.to_owned(), allowed })
            }
            _ => bail!("field `kind`: unknown wrapper kind {kind}; expected \"{STORED_COUNTER}\" or \"{CALLER}\""),
        };
        if let Some(extra) = fields.keys().next() {
            bail!("field `{extra}`: not a field of a {kind} wrapper");
        }
        Ok(wrapper)
    }

    /// Reads `<crate_dir>/EVM.json` or, for RFC 0017's declarations, `<crate_dir>/CONTRACT`, whichever is
    /// `present`. Both at once are ambiguous, and so is either beside a program (RFC 0030), which has no wrapper. A
    /// directory, a dangling symlink or an unreadable file is an error, not an absent configuration.
    pub fn load(crate_dir: &Path) -> Result<Option<WrapperFile>> {
        if is_program(crate_dir)? {
            bail!("{} holds a program ({}), not a contract plan", crate_dir.display(), lang::FILE);
        }
        let json = present(crate_dir)?;
        let declared = present_named(crate_dir, declare::FILE)?;
        if json && declared {
            bail!(has_both(crate_dir, FILE, declare::FILE));
        }
        if !json && !declared {
            return Ok(None);
        }
        let path = crate_dir.join(if declared { declare::FILE } else { FILE });
        let source_bytes = std::fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        if !declared {
            return WrapperFile::from_json(source_bytes)
                .map(Some)
                .with_context(|| format!("invalid wrapper {}", path.display()));
        }
        WrapperFile::from_declared(source_bytes, &path).map(Some)
    }

    /// The configuration as recorded in `build.json`.
    pub fn json(&self) -> Value {
        match self {
            Wrapper::StoredCounter(c) => {
                json!({ "version": VERSION, "kind": STORED_COUNTER, "step": c.step, "slot": c.slot })
            }
            Wrapper::Caller(c) => {
                json!({ "version": VERSION, "kind": CALLER, "step": c.step, "allowed": c.allowed.to_string() })
            }
            Wrapper::Contract(p) => p.json(),
        }
    }
}

/// Whether `dir` holds an `EVM.json` entry of any kind. A dangling symlink or a directory is present, so reading
/// it fails instead of selecting the pure ABI. An entry that cannot be checked is an error.
pub fn present(dir: &Path) -> Result<bool> {
    present_named(dir, FILE)
}

/// `dir` holds two files that each configure its contract.
fn has_both(dir: &Path, one: &str, other: &str) -> KnownFailure {
    KnownFailure::config(
        format!("{} has both {one} and {other}, and either alone configures the contract", dir.display()),
        "Keep one of the two files.",
    )
}

/// Whether `dir` holds a program's `contract.barchan` (RFC 0030). Fails if it also holds another configuration.
pub fn is_program(dir: &Path) -> Result<bool> {
    if !present_named(dir, lang::FILE)? {
        return Ok(false);
    }
    for source in Source::ALL {
        if present_named(dir, source.file_name())? {
            bail!(has_both(dir, lang::FILE, source.file_name()));
        }
    }
    Ok(true)
}

/// Whether `dir` holds an entry called `name`, by `present`'s rules.
pub fn present_named(dir: &Path, name: &str) -> Result<bool> {
    let path = dir.join(name);
    match path.symlink_metadata() {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e).with_context(|| format!("could not check {}", path.display())),
    }
}

pub(crate) fn take(fields: &mut BTreeMap<String, Value>, name: &str) -> Result<Value> {
    fields.remove(name).ok_or_else(|| anyhow!("field `{name}`: missing"))
}

/// Parses JSON bytes into a `serde_json::Value`, rejecting duplicate object keys at every depth.
pub(crate) fn parse_strict_json(bytes: &[u8]) -> Result<Value> {
    let text = std::str::from_utf8(bytes).context("not UTF-8")?;
    let Strict(val) = serde_json::from_str(text).context("not valid JSON")?;
    Ok(val)
}

/// A JSON object whose keys are distinct, at every depth. `serde_json::Value` would silently keep the last of
/// two.
pub(crate) struct Object(pub(crate) BTreeMap<String, Value>);

impl<'de> Deserialize<'de> for Object {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Object, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Object;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a JSON object")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Object, A::Error> {
                let mut out = BTreeMap::new();
                while let Some((k, Strict(v))) = map.next_entry::<String, Strict>()? {
                    if out.contains_key(&k) {
                        return Err(serde::de::Error::custom(format!("field `{k}`: duplicate")));
                    }
                    out.insert(k, v);
                }
                Ok(Object(out))
            }
        }
        d.deserialize_map(V)
    }
}

/// Any JSON value whose objects, at every depth, have distinct keys.
struct Strict(Value);

impl<'de> Deserialize<'de> for Strict {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Strict, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Strict;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a JSON value")
            }
            fn visit_bool<E>(self, v: bool) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::Bool(v)))
            }
            fn visit_i64<E>(self, v: i64) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::from(v)))
            }
            fn visit_u64<E>(self, v: u64) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::from(v)))
            }
            fn visit_f64<E>(self, v: f64) -> std::result::Result<Strict, E> {
                Ok(Strict(serde_json::Number::from_f64(v).map_or(Value::Null, Value::Number)))
            }
            fn visit_str<E>(self, v: &str) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::String(v.to_owned())))
            }
            fn visit_string<E>(self, v: String) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::String(v)))
            }
            fn visit_unit<E>(self) -> std::result::Result<Strict, E> {
                Ok(Strict(Value::Null))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Strict, A::Error> {
                let mut out = vec![];
                while let Some(Strict(v)) = seq.next_element::<Strict>()? {
                    out.push(v);
                }
                Ok(Strict(Value::Array(out)))
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Strict, A::Error> {
                let mut out = serde_json::Map::new();
                while let Some((k, Strict(v))) = map.next_entry::<String, Strict>()? {
                    if out.contains_key(&k) {
                        return Err(serde::de::Error::custom(format!("field `{k}`: duplicate")));
                    }
                    out.insert(k, v);
                }
                Ok(Strict(Value::Object(out)))
            }
        }
        d.deserialize_any(V)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_rfc_configuration_round_trips() {
        let text = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0}"#;
        let w = Wrapper::parse(text.as_bytes()).unwrap();
        assert_eq!(w, Wrapper::StoredCounter(StoredCounter { step: "increment".into(), slot: 0 }));
        assert_eq!(w.json().to_string(), text);
    }

    #[test]
    fn only_a_missing_file_selects_the_pure_abi() {
        let dir = tempfile::tempdir().unwrap();
        assert_eq!(Wrapper::load(dir.path()).unwrap(), None);
        let path = dir.path().join(FILE);
        std::os::unix::fs::symlink(dir.path().join("nowhere"), &path).unwrap();
        assert!(Wrapper::load(dir.path()).is_err(), "a dangling symlink");
        std::fs::remove_file(&path).unwrap();
        std::fs::create_dir(&path).unwrap();
        assert!(Wrapper::load(dir.path()).is_err(), "a directory");
        std::fs::remove_dir(&path).unwrap();
        let text = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0}"#;
        std::fs::write(&path, text).unwrap();
        let file = Wrapper::load(dir.path()).unwrap().unwrap();
        assert_eq!((file.wrapper, file.bytes), (Wrapper::parse(text.as_bytes()).unwrap(), text.as_bytes().to_vec()));
        assert_eq!((file.source, file.source_bytes), (Source::Json, text.as_bytes().to_vec()));
        // RFC 0017: declarations beside an EVM.json are ambiguous.
        std::fs::write(dir.path().join(declare::FILE), "").unwrap();
        let err = format!("{:#}", Wrapper::load(dir.path()).unwrap_err());
        assert!(err.contains("both EVM.json and CONTRACT"), "{err}");
    }

    #[test]
    fn malformed_configurations_name_the_field() {
        let base = |slot: &str| format!(r#"{{"version":1,"kind":"stored-counter","step":"increment","slot":{slot}}}"#);
        let cases = [
            (base("1"), "`slot`"),
            (base("\"0\""), "`slot`"),
            (base("0.5"), "`slot`"),
            (base("0.0"), "`slot`"),
            (base("-0"), "`slot`"),
            (base("1e0"), "`slot`"),
            (base("-1"), "`slot`"),
            (base("18446744073709551616"), "`slot`"),
            (r#"{"version":2,"kind":"stored-counter","step":"increment","slot":0}"#.into(), "`version`"),
            (r#"{"version":2,"kind":"owner","step":"increment","slot":0}"#.into(), "`kind`"),
            (r#"{"version":3,"kind":"stored-counter","step":"increment","slot":0}"#.into(), "`version`"),
            (r#"{"version":"1","kind":"stored-counter","step":"increment","slot":0}"#.into(), "`version`"),
            (r#"{"version":1,"kind":"owner","step":"increment","slot":0}"#.into(), "`kind`"),
            (r#"{"version":1,"kind":"stored-counter","slot":0}"#.into(), "`step`"),
            (r#"{"version":1,"kind":"stored-counter","step":7,"slot":0}"#.into(), "`step`"),
            (r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0,"owner":0}"#.into(), "`owner`"),
            (r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0,"slot":0}"#.into(), "`slot`"),
            (r#"{"version":1,"kind":"stored-counter","step":"increment","step":"x","slot":0}"#.into(), "`step`"),
        ];
        for (text, field) in cases {
            let err = format!("{:#}", Wrapper::parse(text.as_bytes()).unwrap_err());
            assert!(err.contains(field), "{text}: {err}");
        }
        for text in ["", "[]", "null", "{} {}", "{\"version\":1"] {
            assert!(Wrapper::parse(text.as_bytes()).is_err(), "{text}");
        }
    }
}

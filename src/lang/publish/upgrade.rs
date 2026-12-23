//! Compares a program's storage layout with one that is already deployed, before an upgrade reads the old state.
//!
//! Every field of the old layout must still be there, at the same bytes, with a type that reads and writes them alike.
//! New fields are fine. The old layout is a program's build, or solc's `storageLayout` in a file: solc's own, that of an
//! artifact of Forge, or that of `barchan foundry-artifact`.
//!
//! **Older versions.** Before Barchan packed fields, it stored each one as `layout whole` does, and neither its builds nor
//! its artifacts said so. Solidity's rule read from such a file would accept a new field in bytes that an old `intN`
//! wrote, so `read_file` finds out which version wrote a file that names no rule, and refuses one that it can't place. A
//! build of that time may no longer compile, because its contract now has to name a rule. Its manifest lists every field,
//! and that list is then taken as it stands.

use std::collections::{BTreeSet, HashMap};
use std::fmt;
use std::fs;
use std::ops::Range;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::layout::{RULE_KEY, RULES, VALUE_KEY, WHOLE, enum_id, rule, storage_layout};
use super::{SOURCES_FILE, parse_sources, published, sections};
use crate::artifacts;
use crate::foundry;
use crate::lang::ast::{Decl, Enum, Name};
use crate::lang::check;
use crate::lang::ir::{Program, Region};
use crate::lang::load;
use crate::wrapper::parse_strict_json;

/// Where an old field is, and where it is now.
pub struct Change {
    pub field: String,
    /// What happened to it, such as `moves`.
    pub what: String,
    pub old: String,
    /// `None` when the field is gone.
    pub new: Option<String>,
}

/// As in "`a` moves: slot 0 …, now slot 1 …".
impl fmt::Display for Change {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "`{}` {}: {}", self.field, self.what, self.old)?;
        self.new.iter().try_for_each(|new| write!(f, ", now {new}"))
    }
}

pub struct Upgrade {
    /// What makes the old state unreadable. Empty when the new program keeps it.
    pub changes: Vec<Change>,
    /// What to know that loses no state.
    pub notes: Vec<String>,
    /// The new fields, each with its place.
    pub appended: Vec<String>,
}

impl Upgrade {
    pub fn json(&self) -> Value {
        let change = |c: &Change| json!({ "field": c.field, "change": c.what, "old": c.old, "new": c.new });
        json!({
            "changes": self.changes.iter().map(change).collect::<Vec<_>>(),
            "notes": self.notes,
            "appended": self.appended,
        })
    }
}

/// Compares the layout of `new` with the one at `old`: the directory of a program's build, or a JSON file.
pub fn compare_layout(new: &Program, old: &Path) -> Result<Upgrade> {
    let mut notes = vec![];
    let old = if old.is_dir() { read_build(old, &mut notes)? } else { read_file(old)? };
    let new = Layout::of(new)?;
    let mut found = compare(&old.fields, &old.types, &new.fields, &new.types);
    let transient = compare(&old.transient, &old.transient_types, &new.transient, &new.transient_types);
    notes.append(&mut found.notes);
    notes.extend(transient.changes.iter().map(|c| format!("the transient field {c}; no value outlasts a transaction")));
    Ok(Upgrade { notes, ..found })
}

/// A field as a layout lists it.
struct Entry {
    label: String,
    /// The contract that declares it, where the layout says so.
    owner: Option<String>,
    slot: BigUint,
    offset: u64,
    /// Whether a value shorter than the slot fills it, as `layout whole` stores an `intN` or `bytesN`.
    fills: bool,
    ty: String,
    /// The `bytesN` that each entry of a mapping holds, if `ty` gives the padded word.
    value: Option<String>,
    /// Whether `ty` gives the padded word of an entry that may hold any `bytesN`.
    unknown_width: bool,
}

impl Entry {
    fn same_place(&self, other: &Entry) -> bool {
        (&self.slot, self.offset) == (&other.slot, other.offset)
    }
}

/// A layout's types and the variants of the enums that are known, both by identifier.
#[derive(Default)]
struct Types {
    types: Map<String, Value>,
    enums: HashMap<String, Vec<String>>,
}

struct Layout {
    fields: Vec<Entry>,
    types: Types,
    transient: Vec<Entry>,
    transient_types: Types,
}

impl Layout {
    fn of(program: &Program) -> Result<Layout> {
        let layout = |region| storage_layout(program, region, &program.name);
        let (persistent, transient) = (layout(Region::Persistent), layout(Region::Transient));
        let mut out = Layout::parse(&persistent, Some(&transient))?;
        for (fields, layout) in [(&mut out.fields, &persistent), (&mut out.transient, &transient)] {
            for (field, row) in fields.iter_mut().zip(layout["storage"].as_array().into_iter().flatten()) {
                let index = row["astId"].as_u64().context("a field has no index")?;
                field.owner = Some(plain(&program.storage[index as usize].contract));
            }
        }
        out.types.enums = program.enums.iter().map(|e| (enum_id(&e.name), e.variants.clone())).collect();
        Ok(out)
    }

    fn parse(persistent: &Value, transient: Option<&Value>) -> Result<Layout> {
        let (fields, types) = entries(persistent)?;
        let (transient, transient_types) = transient.map(entries).transpose()?.unwrap_or_default();
        Ok(Layout { fields, types, transient, transient_types })
    }
}

/// The fields and types of one layout object of solc.
fn entries(layout: &Value) -> Result<(Vec<Entry>, Types)> {
    let list = layout["storage"].as_array().context("the layout has no list `storage`")?;
    let entry = |e: &Value| -> Result<Entry> {
        let text = |key: &str| e[key].as_str().with_context(|| format!("a field of the layout has no string `{key}`"));
        Ok(Entry {
            label: text("label")?.to_owned(),
            owner: None,
            slot: text("slot")?.parse().context("a field's slot is not a number")?,
            offset: e["offset"].as_u64().context("a field of the layout has no `offset`")?,
            fills: e["packing"] == WHOLE,
            ty: text("type")?.to_owned(),
            value: e[VALUE_KEY].as_str().map(str::to_owned),
            unknown_width: false,
        })
    };
    let fields = list.iter().map(entry).collect::<Result<Vec<_>>>()?;
    // solc leaves the types out, or writes null, when there is no field.
    let types = Types { types: layout["types"].as_object().cloned().unwrap_or_default(), enums: HashMap::new() };
    fields.iter().try_for_each(|f| types.check(&f.ty, 0))?;
    Ok((fields, types))
}

/// Enums whose label names only one: solc and the ABI give equal names of several files the same label.
fn distinct(enums: impl Iterator<Item = (String, Vec<String>)>) -> HashMap<String, Vec<String>> {
    let mut all: HashMap<String, Vec<Vec<String>>> = HashMap::new();
    enums.for_each(|(label, variants)| all.entry(label).or_default().push(variants));
    all.into_iter().filter_map(|(label, mut found)| Some((label, found.pop().filter(|_| found.is_empty())?))).collect()
}

fn read_file(path: &Path) -> Result<Layout> {
    let bytes = fs::read(path).with_context(|| format!("could not read {}", path.display()))?;
    let v = parse_strict_json(&bytes).with_context(|| format!("{} is not JSON", path.display()))?;
    let before_packing = is_before_packing(&v).with_context(|| path.display().to_string())?;
    let layout = || match &v["storageLayout"] {
        Value::Null if v["storage"].is_array() => Layout::parse(&v, None),
        Value::Null => bail!("it has no `storageLayout`"),
        persistent => Layout::parse(persistent, Some(&v["transientStorageLayout"]).filter(|t| !t.is_null())),
    };
    let mut layout = layout().with_context(|| format!("{} holds no storage layout", path.display()))?;
    if before_packing {
        for e in &mut layout.fields {
            let value = layout.types.value_label(e);
            (e.fills, e.unknown_width) = (is_short(value), value == "bytes32" && e.ty.starts_with("t_mapping("));
        }
    }
    Ok(layout)
}

/// The artifacts of Barchan that did not always name the rule of their layout.
const FOUNDRY_1: &str = "barchan.foundry-artifact/1";

/// Whether a version of Barchan wrote `v` that stored every field as `layout whole` does and did not say so. `false` for
/// the output of solc and Forge. Fails if `v` leaves the rule open.
fn is_before_packing(v: &Value) -> Result<bool> {
    let persistent = if v["storageLayout"].is_null() { v } else { &v["storageLayout"] };
    let named = persistent.get(RULE_KEY);
    if let Some(name) = named {
        ensure!(RULES.iter().any(|r| name == r), "it has the unknown storage rule {name}");
    }
    let again = "pass the artifact directory of the deployed program instead, or its artifact written again by this \
                 version of `barchan foundry-artifact`";
    match v["schema"].as_str() {
        Some(foundry::SCHEMA) => {
            ensure!(named.is_some(), "its `storageLayout` has no `{RULE_KEY}`, which every {} has", foundry::SCHEMA);
            Ok(false)
        }
        // Barchan packed fields in the same version that began to list transient ones, also when there are none. A
        // `CONTRACT` has neither, nor a type that the rules store in different forms.
        Some(FOUNDRY_1) => Ok(named.is_none() && v["transientStorageLayout"].is_null()),
        Some(other) if other.starts_with("barchan.") || crate::legacy::is_legacy_id(other) => {
            bail!("its schema is `{other}`, whose storage layout this version does not read; {again}")
        }
        // solc gives no layout for Yul, so this is the layout of a Barchan artifact without the artifact around it.
        _ if named.is_none() && names_yul(persistent) => bail!(
            "its fields belong to a Yul file, so Barchan wrote this layout, and without `{RULE_KEY}` nothing shows how \
             an `intN` or `bytesN` is stored; {again}"
        ),
        _ => Ok(false),
    }
}

/// Whether a field of the layout belongs to a contract in a Yul file.
fn names_yul(layout: &Value) -> bool {
    let fields = layout["storage"].as_array().into_iter().flatten();
    fields.into_iter().filter_map(|e| e["contract"].as_str()).any(|contract| contract.contains(".yul:"))
}

fn read_build(dir: &Path, notes: &mut Vec<String>) -> Result<Layout> {
    let manifest = artifacts::read_digests_of_any_version(dir)?;
    if artifacts::is_old_program(&manifest) {
        read_old_build(dir, &manifest, notes)
    } else {
        Layout::of(&published(dir)?.program)
    }
}

/// The layout of a program that an older version built. Its sources say the most, if they still give the places that its
/// manifest records.
fn read_old_build(dir: &Path, manifest: &Value, notes: &mut Vec<String>) -> Result<Layout> {
    let sources = parse_sources(&fs::read(dir.join(SOURCES_FILE))?).with_context(|| format!("in {SOURCES_FILE}"))?;
    let loaded = load::from_sources(sources)?;
    let program = check::check(&loaded).map_err(anyhow::Error::from);
    let same = program.and_then(|p| if has_places(&p, manifest) { Ok(p) } else { bail!("they give other places now") });
    let failed = match same {
        Ok(program) => return Layout::of(&program),
        Err(e) => e,
    };
    let what = "the old sources do not give the layout that build.json records";
    ensure!(manifest["layout"].is_null(), "{what}: {failed:#}");
    notes.push(format!("{what}, so build.json alone gives the old layout: {failed:#}"));
    let rows = manifest["storage"].as_array().context("build.json lists no `storage`")?;
    recorded(rows, loaded.files.iter().flat_map(|f| &f.decls))
}

/// Whether `manifest` records the fields of `program` where they are now, under the same rule.
fn has_places(program: &Program, manifest: &Value) -> bool {
    let places = |rows: &Value| -> Vec<[Value; 4]> {
        let place = |row: &Value| ["name", "contract", "slot", "offset"].map(|key| row[key].clone());
        rows.as_array().into_iter().flatten().map(place).collect()
    };
    let sections: Map<String, Value> = sections(program).into_iter().map(|(k, v)| (k.to_owned(), v)).collect();
    let same_rule = match &manifest["layout"]["rule"] {
        // Every field that this version could store in two forms makes a contract name the rule.
        Value::Null => rule(program) == "either",
        recorded => recorded == rule(program),
    };
    // A changed `layout` is no evidence, whichever of the two is right.
    let listed = |layout: &Value| places(&layout["storageLayout"]["storage"]);
    let same_layout = manifest["layout"].is_null()
        || listed(&manifest["layout"]) == listed(sections.get("layout").unwrap_or(&Value::Null));
    same_rule && same_layout && sections.get("storage").map(places) == Some(places(&manifest["storage"]))
}

/// The number after `prefix`, such as 128 in `uint128`.
fn number_after(prefix: &str, name: &str) -> Option<u32> {
    name.strip_prefix(prefix)?.parse().ok()
}

/// The bytes of a word type that is not an enum.
fn word_bytes(name: &str) -> Option<u32> {
    match name {
        "bool" => Some(1),
        "address" => Some(20),
        _ => {
            let bits = number_after("uint", name).or(number_after("int", name));
            bits.map(|bits| bits / 8).or(number_after("bytes", name))
        }
    }
}

/// Whether `layout whole` stores the type in another form than Solidity does: an `intN` or `bytesN` that fills its slot.
fn is_short(name: &str) -> bool {
    number_after("int", name).is_some_and(|bits| bits < 256) || number_after("bytes", name).is_some_and(|n| n < 32)
}

/// The layout in the manifest of a build from before Barchan packed fields: words and mappings of words, each with slots
/// of its own.
fn recorded<'a>(rows: &[Value], decls: impl Iterator<Item = &'a Decl>) -> Result<Layout> {
    let enums = distinct(decls.flat_map(declared_enums));
    let (mut types, mut variants) = (Map::new(), HashMap::new());
    // Adds a word type, and returns its identifier and label.
    let mut word = |name: &str| -> (String, String) {
        let bytes = word_bytes(name);
        let label = if bytes.is_some() { name.to_owned() } else { format!("enum {}", plain(name)) };
        let id = format!("t_{name}");
        if let Some(found) = enums.get(&label) {
            variants.insert(id.clone(), found.clone());
        }
        let bytes = bytes.unwrap_or(1).to_string();
        types.insert(id.clone(), json!({ "encoding": "inplace", "label": label, "numberOfBytes": bytes }));
        (id, label)
    };
    let mut maps = vec![];
    let mut fields = vec![];
    for row in rows {
        let text = |v: &Value| v.as_str().map(str::to_owned).context("build.json: a storage field lacks a string");
        let keys = row["keys"].as_array().context("build.json: a storage field has no `keys`")?;
        let slot = row["slot"].as_u64().map(|n| n.to_string()).or(row["slot"].as_str().map(str::to_owned));
        let name = text(&row["type"])?;
        let short_bytes = number_after("bytes", &name).filter(|n| *n < 32);
        let value = if short_bytes.is_some() && !keys.is_empty() { "bytes32" } else { &name };
        let (mut ty, mut label) = word(value);
        for key in keys.iter().rev() {
            let (key, key_label) = word(&text(key)?);
            label = format!("mapping({key_label} => {label})");
            let id = format!("t_mapping({key},{ty})");
            let parts =
                json!({ "encoding": "mapping", "label": label, "numberOfBytes": "32", "key": key, "value": ty });
            maps.push((id.clone(), parts));
            ty = id;
        }
        fields.push(Entry {
            label: text(&row["name"])?,
            owner: Some(plain(&text(&row["contract"])?)),
            slot: slot.context("build.json: a storage field has no `slot`")?.parse()?,
            offset: short_bytes.filter(|_| keys.is_empty()).map_or(0, |n| u64::from(32 - n)),
            fills: is_short(&name),
            ty,
            value: (value != name).then_some(name),
            unknown_width: false,
        });
    }
    types.extend(maps);
    let types = Types { types, enums: variants };
    Ok(Layout { fields, types, transient: vec![], transient_types: Types::default() })
}

/// A name without the numbers that tell equal names of several files apart.
fn plain(name: &str) -> String {
    let parts: Vec<&str> = name.split('.').map(|part| part.split('$').next().unwrap_or(part)).collect();
    parts.join(".")
}

/// The enums that `decl` declares, by solc's label.
fn declared_enums(decl: &Decl) -> Vec<(String, Vec<String>)> {
    let named = |owner: Option<&Name>, e: &Enum| {
        let owner = owner.map(|o| format!("{}.", o.text)).unwrap_or_default();
        (format!("enum {owner}{}", e.name.text), e.variants.iter().map(|v| v.text.clone()).collect())
    };
    match decl {
        Decl::Enum(e) => vec![named(None, e)],
        Decl::Library(l) => l.enums.iter().map(|e| named(Some(&l.name), e)).collect(),
        Decl::Contract(c) => c.enums.iter().map(|e| named(Some(&c.name), e)).collect(),
        _ => vec![],
    }
}

/// How deep the types of a layout may nest. solc's and Barchan's limits are lower.
const MAX_DEPTH: usize = 256;

impl Types {
    fn text<'a>(&'a self, id: &str, key: &str) -> &'a str {
        self.types[id][key].as_str().unwrap_or_default()
    }

    /// Fails unless the type and every type inside it is described.
    fn check(&self, id: &str, depth: usize) -> Result<()> {
        let ty = self.types.get(id).with_context(|| format!("the layout does not describe the type `{id}`"))?;
        ensure!(depth < MAX_DEPTH, "the type `{id}` nests too deep");
        for key in ["encoding", "label", "numberOfBytes"] {
            ensure!(ty[key].is_string(), "the type `{id}` has no `{key}`");
        }
        let label = self.text(id, "label");
        let is_struct = ty["encoding"] == "inplace" && label.starts_with("struct ") && !label.ends_with(']');
        ensure!(!is_struct || members(ty).next().is_some(), "the struct type `{id}` has no `members`");
        let parts: &[&str] = match ty["encoding"].as_str() {
            Some("mapping") => &["key", "value"],
            Some("dynamic_array") => &["base"],
            _ if label.ends_with(']') => &["base"],
            _ => &[],
        };
        for key in parts {
            let part = ty[key].as_str().with_context(|| format!("the type `{id}` has no `{key}`"))?;
            self.check(part, depth + 1)?;
        }
        for m in members(ty) {
            let whole = m["label"].is_string() && m["slot"].is_string() && m["offset"].is_u64();
            let part = m["type"].as_str().filter(|_| whole);
            self.check(part.with_context(|| format!("a member of the type `{id}` is incomplete"))?, depth + 1)?;
        }
        Ok(())
    }

    /// The label without the distinctions that storage does not have: a contract is its address, and an enum is the
    /// same one in a contract with another name.
    fn plain_label(&self, id: &str) -> &str {
        match self.text(id, "label") {
            label if label.starts_with("contract ") || label == "address payable" => "address",
            label if label.starts_with("enum ") => label.rsplit(['.', ' ']).next().unwrap_or(label),
            label => label,
        }
    }

    /// The slots of an array of fixed length, from the first to the one after the last, and the label of its elements.
    fn fixed_array(&self, e: &Entry) -> Option<(Range<BigUint>, &str)> {
        let base = self.types[&e.ty]["base"].as_str().filter(|_| self.text(&e.ty, "encoding") == "inplace")?;
        let bytes: BigUint = self.text(&e.ty, "numberOfBytes").parse().ok()?;
        Some((e.slot.clone()..&e.slot + bytes / 32u8, self.text(base, "label")))
    }

    /// The same for a storage gap: an array that holds nothing, and keeps slots free for later fields.
    fn gap(&self, e: &Entry) -> Option<(Range<BigUint>, &str)> {
        self.fixed_array(e).filter(|_| e.label.trim_start_matches('_').starts_with("gap"))
    }

    /// The label of the field's type, or of the values at the end of its mappings.
    fn value_label(&self, e: &Entry) -> &str {
        let mut ty = e.ty.as_str();
        while let Some(value) = self.types[ty]["value"].as_str() {
            ty = value;
        }
        self.text(ty, "label")
    }

    /// The length of the `bytesN` that the field, or each entry of its mapping, holds.
    fn bytes_width(&self, e: &Entry) -> Option<u32> {
        number_after("bytes", e.value.as_deref().unwrap_or_else(|| self.value_label(e)))
    }
}

fn members(ty: &Value) -> impl Iterator<Item = &Value> {
    ty["members"].as_array().into_iter().flatten()
}

/// What is wrong with a mapping whose old artifact gives the padded word in place of the `bytesN`.
const UNKNOWN_WIDTH: &str = "may get shorter values (the old version of Barchan that wrote this artifact lists every \
                             `bytesN` in a mapping as `bytes32`; pass the artifact directory of that build, which \
                             records the length)";

/// How the old and the new values of a field differ.
struct Comparison<'a> {
    old: &'a Types,
    new: &'a Types,
    /// The enums whose variants one side does not list.
    unlisted: BTreeSet<&'a str>,
}

impl<'a> Comparison<'a> {
    /// Why values of the old type `a` cannot be read as the new type `b`, or `None` if they can.
    fn differ(&mut self, a: &str, b: &str) -> Option<String> {
        let (old, new) = (self.old, self.new);
        let (ta, tb) = (&old.types[a], &new.types[b]);
        let (la, lb) = (old.text(a, "label"), new.text(b, "label"));
        let other = || Some(format!("`{la}` is now `{lb}`"));
        if ta["encoding"] != tb["encoding"] {
            return other();
        }
        if let (Some(x), Some(y)) = (ta["base"].as_str(), tb["base"].as_str()) {
            // The outermost length, which is the last one: `uint8[][2]` has 2 elements.
            let length = |label: &'a str| label.rsplit_once('[').map(|(_, length)| length);
            if length(la) != length(lb) {
                return other();
            }
            let resized = old.text(x, "numberOfBytes") != new.text(y, "numberOfBytes");
            let resized = resized.then(|| format!("the elements of `{la}` have another size"));
            return self.differ(x, y).or(resized);
        }
        if let (Some(x), Some(y)) = (ta["value"].as_str(), tb["value"].as_str()) {
            let (key, new_key) = (old.text(a, "key"), new.text(b, "key"));
            return self.differ(key, new_key).or_else(|| self.differ(x, y));
        }
        if ta["members"].is_array() && tb["members"].is_array() {
            return self.members_differ(a, b);
        }
        let form = |ty: &Value| ["base", "value", "members"].map(|key| ty[key].is_null());
        if form(ta) != form(tb)
            || old.plain_label(a) != new.plain_label(b)
            || la.starts_with("enum ") != lb.starts_with("enum ")
            || ta["numberOfBytes"] != tb["numberOfBytes"]
        {
            return other();
        }
        if la.starts_with("enum ") {
            let (Some(x), Some(y)) = (old.enums.get(a), new.enums.get(b)) else {
                self.unlisted.insert(la);
                return None;
            };
            if !y.starts_with(x) {
                return Some(format!("`{la}` had the variants {} and now has {}", x.join(", "), y.join(", ")));
            }
        }
        None
    }

    /// `differ` for two structs.
    fn members_differ(&mut self, a: &str, b: &str) -> Option<String> {
        let struct_label = self.old.text(a, "label");
        // A new member is fine at the end: the size of an array's elements and the place of a later field show the rest.
        members(&self.old.types[a]).find_map(|m| {
            let label = m["label"].as_str().unwrap_or_default();
            let Some(n) = members(&self.new.types[b]).find(|n| n["label"] == m["label"]) else {
                return Some(format!("`{struct_label}` no longer has `{label}`"));
            };
            let place = |m: &Value| format!("slot {} byte {}", m["slot"].as_str().unwrap_or_default(), m["offset"]);
            if place(m) != place(n) {
                return Some(format!("`{label}` of `{struct_label}` moves from {} to {}", place(m), place(n)));
            }
            let (x, y) = (m["type"].as_str().unwrap_or_default(), n["type"].as_str().unwrap_or_default());
            self.differ(x, y).map(|why| format!("in `{label}` of `{struct_label}`, {why}"))
        })
    }

    fn place(types: &Types, e: &Entry) -> String {
        let how = match &e.value {
            Some(value) if e.fills => format!(" of `{value}`, filling the slot"),
            _ if e.fills => ", filling the slot".to_owned(),
            _ => String::new(),
        };
        format!("slot {} byte {} `{}`{how}", e.slot, e.offset, types.text(&e.ty, "label"))
    }

    /// What happens to the old field `a`, now `b`, if that loses its state.
    fn change(&mut self, a: &Entry, b: &Entry) -> Option<Change> {
        let mut what = vec![];
        if !a.same_place(b) {
            what.push("moves".to_owned());
        }
        // A `bytesN` starts at the first byte of its word, so a longer one reads it.
        let (width, new_width) = (self.old.bytes_width(a), self.new.bytes_width(b));
        if let Some(why) = self.differ(&a.ty, &b.ty) {
            what.push(format!("changes type ({why})"));
        } else if (a.value.is_some() || b.value.is_some()) && width.is_some() && new_width.is_some() {
            if width > new_width {
                what.push(if a.unknown_width { UNKNOWN_WIDTH.to_owned() } else { "gets shorter values".to_owned() });
            }
        } else if a.fills != b.fills {
            what.push(
                "is stored in another form (Solidity and `layout packed` use only a value's own bytes)".to_owned(),
            );
        }
        (!what.is_empty()).then(|| Change {
            field: a.label.clone(),
            what: what.join(" and "),
            old: Self::place(self.old, a),
            new: Some(Self::place(self.new, b)),
        })
    }
}

/// Whether an old and a new field of one name may be the same field.
type Fits<'a> = &'a dyn Fn(&Entry, &Entry) -> bool;

/// The field of `new` that each field of `old` became, and the fields that only `new` has.
///
/// Two contracts of one program may each have a private field of the same name. The contract tells them apart where both
/// sides name it. Otherwise a field at its old place is taken to be itself, and the last result names such labels. Only
/// fields that `may_pair` are the same.
fn pair<'b>(
    old: &[Entry],
    new: &'b [Entry],
    old_types: &Types,
    may_pair: Fits,
) -> (Vec<Option<&'b Entry>>, Vec<&'b Entry>, BTreeSet<String>) {
    let mut free: Vec<Option<&Entry>> = new.iter().map(Some).collect();
    let mut kept: Vec<Option<&Entry>> = vec![None; old.len()];
    let same_owner = |a: &Entry, b: &Entry| a.owner.is_some() && a.owner == b.owner;
    let passes: [Fits; 4] =
        [&|a, b| same_owner(a, b) && a.same_place(b), &|a, b| same_owner(a, b), &|a, b| a.same_place(b), &|_, _| true];
    for fits in passes {
        for (a, kept) in old.iter().zip(&mut kept).filter(|(_, kept)| kept.is_none()) {
            *kept = free
                .iter_mut()
                .find(|b| b.is_some_and(|b| a.label == b.label && fits(a, b) && may_pair(a, b)))
                .and_then(Option::take);
        }
    }
    let named = |list: &[Entry], a: &Entry| list.iter().filter(|e| e.label == a.label).count();
    let owned = |list: &[Entry], a: &Entry| list.iter().filter(|e| e.label == a.label && same_owner(a, e)).count();
    let guessed = |a: &Entry| (named(old, a) > 1 || named(new, a) > 1) && (owned(old, a), owned(new, a)) != (1, 1);
    let guessed = old.iter().filter(|a| old_types.gap(a).is_none() && guessed(a)).map(|a| a.label.clone()).collect();
    (kept, free.into_iter().flatten().collect(), guessed)
}

/// What the fields `old` lose in `new`, and the fields that only `new` has.
fn compare(old: &[Entry], old_types: &Types, new: &[Entry], new_types: &Types) -> Upgrade {
    // What is left of a gap lies in its old slots. Any other field of that name is new, because a gap has nothing to move.
    let may_pair = |a: &Entry, b: &Entry| {
        let Some((free, element)) = old_types.gap(a) else { return true };
        new_types.fixed_array(b).is_some_and(|(left, new_element)| {
            free.start <= left.start && left.end <= free.end && element == new_element
        })
    };
    let (kept, added, guessed) = pair(old, new, old_types, &may_pair);
    let mut both = Comparison { old: old_types, new: new_types, unlisted: BTreeSet::new() };
    let mut notes: Vec<String> = guessed
        .into_iter()
        .map(|label| {
            format!(
                "several fields are named `{label}`, and nothing shows which of the old ones each is now: check that the \
                 bases keep their order"
            )
        })
        .collect();
    let mut changes = vec![];
    for (a, b) in old.iter().zip(kept) {
        let used = old_types.gap(a).is_some_and(|gap| b.and_then(|b| new_types.fixed_array(b)) != Some(gap));
        if used {
            let now = b.map_or_else(|| "none are".to_owned(), |b| format!("`{}` is", new_types.text(&b.ty, "label")));
            let was = old_types.text(&a.ty, "label");
            notes.push(format!("new fields may use slots of the gap `{}`: `{was}` was free, and {now} left", a.label));
        } else if let Some(b) = b {
            changes.extend(both.change(a, b));
        } else {
            let heir = new.iter().find(|b| a.same_place(b)).map(|b| format!("; `{}` is at its place", b.label));
            let what = format!("disappears{}", heir.unwrap_or_default());
            changes.push(Change { field: a.label.clone(), what, old: Comparison::place(old_types, a), new: None });
        }
    }
    notes.extend(both.unlisted.iter().map(|label| {
        format!("the variants of `{label}` are not compared, because a layout does not list them: check their order")
    }));
    let place = |b: &Entry| format!("`{}` at {}", b.label, Comparison::place(new_types, b));
    Upgrade { changes, notes, appended: added.into_iter().map(place).collect() }
}

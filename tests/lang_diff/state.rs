//! Random operations on stored values: packed, transient and inherited fields, growing lists, structs, `bytes` and
//! `string`. Each program has four contracts in a diamond without a common base, and each of them has fields of its own.
//!
//! An entry point runs a few statements that write some place in the fields, most often from an argument or another
//! place. Later calls find what the earlier ones left, so a slot that keeps a stale byte shows.

use std::fmt::Write;

use crate::lang_common::Rng;
use crate::shapes::{Shape, Shapes, Types};

/// The entry points that write, and the calls of one round. The last one reads everything.
const ENTRIES: usize = 8;
const CALLS: usize = 20;

struct Field {
    name: String,
    shape: Shape,
    /// Whether it maps a `uint256` to values of the shape.
    mapped: bool,
    transient: bool,
}

/// A part of a stored value.
struct Place {
    text: String,
    shape: Shape,
    /// What must hold for its list indexes to be in range.
    guards: Vec<String>,
}

/// Writes one function's statements. Its first parameter is `i: uint256`.
struct Body<'r, 'f> {
    rng: &'r mut Rng,
    /// The fields that the function sees.
    fields: &'f [Field],
    /// The parameters after `i`, or `None` if the function takes no more.
    params: Option<Vec<Shape>>,
    out: String,
}

impl Body<'_, '_> {
    /// Some place whose shape `fits`, if a few tries find one.
    fn place(&mut self, fits: impl Fn(&Shape) -> bool) -> Option<Place> {
        (0..30).find_map(|_| {
            let field = &self.fields[self.rng.below(self.fields.len())];
            let key = if field.mapped { "[i % 3]" } else { "" };
            let mut place = Place { text: format!("{}{key}", field.name), shape: field.shape.clone(), guards: vec![] };
            loop {
                let leaf = matches!(place.shape, Shape::Word(..) | Shape::Text(_));
                if fits(&place.shape) && (leaf || self.rng.below(2) == 0) {
                    return Some(place);
                }
                if leaf {
                    return None;
                }
                self.descend(&mut place);
            }
        })
    }

    /// Moves to a random field or element.
    fn descend(&mut self, place: &mut Place) {
        let rng = &mut *self.rng;
        let (part, shape) = match &place.shape {
            Shape::Struct(_, fields) => {
                let n = rng.below(fields.len());
                (format!(".f{n}"), fields[n].clone())
            }
            Shape::Fixed(element, len) => {
                let index = if rng.below(2) == 0 { rng.below(*len).to_string() } else { format!("i % {len}") };
                (format!("[{index}]"), (**element).clone())
            }
            Shape::List(element) => {
                let (index, least) = match rng.below(4) {
                    0 => (format!("i % {}.length", place.text), 0),
                    1 => ("1".to_owned(), 1),
                    _ => ("0".to_owned(), 0),
                };
                // Now and then it may be out of range, which undoes the call.
                if rng.below(16) > 0 {
                    place.guards.push(format!("{}.length > {least}", place.text));
                }
                (format!("[{index}]"), (**element).clone())
            }
            Shape::Word(..) | Shape::Text(_) => unreachable!("a leaf has no parts"),
        };
        place.text += &part;
        place.shape = shape;
    }

    /// A value of `shape` for `place`: a parameter, or a copy of another place whose guards `place` takes over.
    fn value(&mut self, shape: &Shape, place: &mut Place) -> Option<String> {
        if (self.params.is_none() || self.rng.below(3) == 0)
            && let Some(from) = self.place(|s| s == shape)
        {
            place.guards.extend(from.guards);
            return Some(from.text);
        }
        let params = self.params.as_mut()?;
        let known = params.iter().position(|p| p == shape).filter(|_| self.rng.below(2) == 0);
        let n = known.unwrap_or_else(|| {
            params.push(shape.clone());
            params.len() - 1
        });
        Some(format!("p{n}"))
    }

    /// Adds one random statement. A kind for which there is no place or value adds none.
    fn statement(&mut self) -> Option<()> {
        let list = |s: &Shape| matches!(s, Shape::List(_));
        let element = |place: &Place| match &place.shape {
            Shape::List(element) => (**element).clone(),
            other => unreachable!("not a list: {other:?}"),
        };
        let kind = self.rng.below(14);
        let mut to = match kind {
            0..5 => self.place(list)?,
            5 => self.place(|s| matches!(s, Shape::Word(name, _) if name.contains("int")))?,
            _ => self.place(|_| true)?,
        };
        let text = to.text.clone();
        let statement = match kind {
            0..3 => format!("{text}.push({});", self.value(&element(&to), &mut to)?),
            3 => format!("{text}.push();"),
            4 => {
                if self.rng.below(16) > 0 {
                    to.guards.push(format!("{text}.length > 0"));
                }
                format!("{text}.pop();")
            }
            5 => {
                let op = *self.rng.pick(&["+%", "-%", "*%", "^", "|"]);
                format!("{text} {op}= {};", self.value(&to.shape.clone(), &mut to)?)
            }
            6 | 7 => format!("delete {text};"),
            8 => {
                let other = self.place(|s| *s == to.shape)?;
                to.guards.extend(other.guards);
                format!("({text}, {0}) = ({0}, {text});", other.text)
            }
            9 => {
                // The copy in memory keeps what the place held.
                let other = self.place(|s| *s == to.shape)?;
                to.guards.extend(other.guards);
                format!("let old = {text}; delete {text}; {} = old;", other.text)
            }
            _ => format!("{text} = {};", self.value(&to.shape.clone(), &mut to)?),
        };
        // A block of its own, since a statement may bind `old`.
        let guard = if to.guards.is_empty() { "true".to_owned() } else { to.guards.join(" && ") };
        writeln!(self.out, "        if {guard} {{ {statement} }}").unwrap();
        Some(())
    }
}

/// Whether an argument could fit overloads for both shapes. A word also fits a wider type of its kind.
fn ambiguous(a: &Shape, b: &Shape) -> bool {
    let kind = |name: &str| name.trim_end_matches(|c: char| c.is_ascii_digit()).to_owned();
    match (a, b) {
        (Shape::Word(a, _), Shape::Word(b, _)) => kind(a) == kind(b),
        _ => a == b,
    }
}

/// The fields of contract `c`, in random order: words that share slots, a list, and a value of any kind.
fn fields(rng: &mut Rng, types: &mut Types, c: usize) -> Vec<Field> {
    let (stored, mapped, transient) = ((false, false), (true, false), (false, true));
    let mut fields = vec![
        (Shape::word(rng), stored),
        (Shape::word(rng), stored),
        (Shape::word(rng), transient),
        (Shape::List(Box::new(types.random(rng, 1))), stored),
        (types.random(rng, 2), stored),
    ];
    if c == 0 {
        fields.push((types.random(rng, 1), mapped));
        fields.push((Shape::word(rng), transient));
    }
    for i in 1..fields.len() {
        fields.swap(i, rng.below(i + 1));
    }
    let named = |(n, (shape, (mapped, transient)))| Field { name: format!("s{c}{n}"), shape, mapped, transient };
    fields.into_iter().enumerate().map(named).collect()
}

/// A random program, and one round of calls.
pub fn program(rng: &mut Rng) -> Shapes {
    let mut types = Types::default();
    let mut source = String::new();
    // Each contract with its bases and the contracts whose fields it sees, which come before it.
    let contracts: [(&str, &str, &[usize]); 4] = [
        ("abstract contract A", "virtual", &[0]),
        ("abstract contract B is A", "virtual override", &[0, 1]),
        ("abstract contract C", "virtual", &[2]),
        ("contract Fuzz is B, C", "override(B, C)", &[0, 1, 2, 3]),
    ];
    let mut own: Vec<Vec<Field>> = (0..contracts.len()).map(|c| fields(rng, &mut types, c)).collect();
    let mut calls = vec![];
    // The shapes that `put` takes so far. One of each overload fills the first field of its shape.
    let mut overloads: Vec<Shape> = vec![];
    for (c, (header, touch, sees)) in contracts.into_iter().enumerate() {
        let layout = match (c, rng.below(6)) {
            (0..3, _) => "",
            (_, 0) => " layout whole",
            (_, 1) => " layout packed at 1000",
            _ => " layout packed",
        };
        writeln!(source, "{header}{layout} {{").unwrap();
        for Field { name, shape, mapped, transient } in &own[c] {
            let (kind, key) = (if *transient { "transient " } else { "" }, if *mapped { "uint256 => " } else { "" });
            writeln!(source, "    storage {kind}{name}: {key}{};", shape.name()).unwrap();
        }
        for field in own[c].iter().filter(|f| !f.mapped) {
            if !overloads.iter().any(|o| ambiguous(o, &field.shape)) {
                overloads.push(field.shape.clone());
                let (name, shape) = (&field.name, field.shape.name());
                writeln!(source, "    fn put(x: {shape}) internal {{ {name} = x; }}").unwrap();
            }
        }
        // `Body` takes the visible fields as one slice.
        let mut visible = vec![];
        sees.iter().for_each(|s| visible.append(&mut own[*s]));
        let mut body = Body { rng: &mut *rng, fields: &visible, params: None, out: String::new() };
        for _ in 0..2 {
            body.statement();
        }
        let next = if touch.contains("override") { "super.touch(i + 1);" } else { "" };
        writeln!(source, "    fn touch(i: uint256) internal {touch} {{\n{}        {next}\n    }}", body.out).unwrap();
        if c == contracts.len() - 1 {
            source += &entries(rng, &visible, &overloads, &mut calls);
        }
        for field in visible {
            let owner = usize::from(field.name.as_bytes()[1] - b'0');
            own[owner].push(field);
        }
        source += "}\n";
    }
    Shapes::new(types.declared() + &source, calls)
}

/// The entry points of the deployed contract. Adds a round of calls of them to `calls`.
fn entries(rng: &mut Rng, fields: &[Field], overloads: &[Shape], calls: &mut Vec<(String, Vec<Shape>)>) -> String {
    let mut source = String::new();
    // Transient values are gone after the call, so each call returns them.
    let transient: Vec<&str> = fields.iter().filter(|f| f.transient).map(|f| f.name.as_str()).collect();
    let mut signatures = vec![];
    for n in 0..ENTRIES {
        let mut body = Body { rng: &mut *rng, fields, params: Some(vec![]), out: String::new() };
        for _ in 0..5 {
            body.statement();
        }
        let mut params = body.params.expect("given above");
        let mut out = body.out;
        if n % 2 == 0 {
            out += "        touch(i);\n";
        } else {
            let shape = rng.pick(overloads).clone();
            writeln!(out, "        put(p{});", params.len()).unwrap();
            params.push(shape);
        }
        let list: String = params.iter().enumerate().map(|(k, p)| format!(", p{k}: {}", p.name())).collect();
        let returned = transient.join(", ");
        writeln!(
            source,
            "    fn f{n}(i: uint256{list}) external -> bytes {{\n{out}        return abi.encode({returned});\n    }}"
        )
        .unwrap();
        params.insert(0, Shape::Word("uint256".to_owned(), 256));
        signatures.push((format!("f{n}"), params));
    }
    let read = fields.iter().filter(|f| !f.transient).flat_map(|f| {
        let keys: &[&str] = if f.mapped { &["[0]", "[1]", "[2]"] } else { &[""] };
        keys.iter().map(|key| format!("{}{key}", f.name))
    });
    let read: Vec<String> = read.collect();
    writeln!(source, "    fn all() external view -> bytes {{ return abi.encode({}); }}", read.join(", ")).unwrap();
    calls.extend((1..CALLS).map(|_| rng.pick(&signatures).clone()));
    calls.push(("all".to_owned(), vec![]));
    source
}

//! Reads the adapter's export of a crate's functions (schemas `barchan-mir 2`, `3`, `4` and `5`).
//!
//! The adapter (`rattle/export/src/main.rt`, a Rattle program linking the pinned compiler's own MIR reader)
//! prints a strict line format. This parser consumes every line exactly, in order, and rejects unknown
//! keywords, extra tokens and trailing data. It checks the encoding and the items' identity; translation
//! policy is in `validate.rs`.
//!
//! ```text
//! barchan-mir 2
//! adapter barchan-export 0.2.0
//! compiler <16 hex: the compiler SOURCE_HASH from the .rtm header>
//! limits max-type-depth <n>
//! crate <name>
//! target //<package>:<name>             the Bazel label of the proved crate the MIR came from
//! functions <f>
//! function <item id, decimal u64> <crate>::<path>        f sections, each up to its `end`
//! generics <parameter_count> <term_count>
//! entry start|resume
//! params <k> <ty>...
//! result <ty>
//! locals <n>
//! local <i> param|var <ty>               n lines, params first
//! ops <m>
//! op <j> <op...>                          m lines
//! end
//!
//! operand := copy <local> | const <ty> <bits> | wide-const <ty> <bits>
//! op      := assign <local> operand <operand>
//!          | assign <local> binary <binop> <mode|-> <ty> <operand> <operand>
//!          | assign <local> unsupported <RvalueVariant>
//!          | return <operand>
//!          | unsupported <StatementVariant>
//! ```
//!
//! Schema 2 exports only top-level statements; a nested body (`Cond`, `Block`, `Loop`, ...) appears as its
//! statement's variant.
//!
//! Schema 3 (adapter 0.3.0, RFC 0004) is for exports in which some function has a top-level branch; the adapter
//! keeps writing schema 2 for straight-line exports. It differs only in the ops section:
//!
//! ```text
//! ops <m> <s>                             m top-level ops; s op lines in all, both arms included
//! op <j> <op...>                          as in schema 2, or
//! op <j> cond <operand> then <n> else <p> followed at once by its arms, in order:
//! op <j>.then.<k> <op...>                 n lines, k = 0..n
//! op <j>.else.<k> <op...>                 p lines, k = 0..p
//! ```
//!
//! An arm's own nested bodies still appear as their statement's variant, so a nested branch arrives as
//! `unsupported Cond`. A schema 3 export must contain at least one `cond`.
//!
//! Schema 4 (adapter 0.4.0, RFC 0010) is for exports in which some function has terms, such as a tuple result.
//! It has schema 3's ops section, and each function's `generics` line is followed by its term table:
//!
//! ```text
//! terms <t>                               t equals generics' term count
//! term <i> type <ty>                      t lines, i = 0..t
//! term <i> tuple <k> <term index>...      a tuple of k earlier terms
//! term <i> unsupported <TermVariant>
//! ```
//!
//! A type may then be `term.<i>`, never a bare `term`, and an op may be
//! `assign <local> construct term.<i> <variant> <k> <operand>...`. A schema 4 export must have some function
//! with terms.
//!
//! Schema 5 (adapter 0.5.0, RFC 0017) is for exports in which some function has a branch inside an arm or a
//! call. It has schema 4's term table, and its arms may hold branches of their own, numbered by their path:
//!
//! ```text
//! op <path> cond <operand> then <n> else <p>    followed at once by its arms, at any depth
//! op <path>.then.<k> <op...>                    e.g. `op 1.then.0.else.2`
//! ```
//!
//! The ops section's `s` counts every op line at every depth. Two more forms read a call and its results:
//!
//! ```text
//! op <path> call <local> <item id> <k> <operand>...      a call of another exported function, by item ID
//! op <path> assign <local> extract <operand> <variant> <field>
//! ```
//!
//! A call of anything else (a method, a generic function, a pointer) stays `unsupported Call`. A schema 5
//! export must have some function with a nested branch or a call.

use std::fmt;
use std::path::Path;
use std::str::FromStr;

use anyhow::{Context, Result, anyhow, bail};

use crate::mir::ir::{BinOp, Function, Local, LocalId, Mode, Op, Operand, Ty, Unsupported, is_identifier, item_id};

pub const MAGIC: &str = "barchan-mir";
/// The schema of an export whose functions are all straight-line.
pub const SCHEMA: u32 = 2;
/// The schema of an export in which some function has a top-level branch (RFC 0004).
pub const SCHEMA_BRANCHING: u32 = 3;
/// The schema of an export in which some function has terms, such as a tuple result (RFC 0010).
pub const SCHEMA_TERMS: u32 = 4;
/// The schema of an export in which some function has a nested branch or a call (RFC 0017).
pub const SCHEMA_NESTED: u32 = 5;
pub const ADAPTER: &str = "barchan-export";
/// Each schema this translator reads, paired with the one adapter version that writes it.
pub const SCHEMAS: &[(u32, &str)] =
    &[(SCHEMA, "0.2.0"), (SCHEMA_BRANCHING, "0.3.0"), (SCHEMA_TERMS, "0.4.0"), (SCHEMA_NESTED, "0.5.0")];

/// Upper bounds on the counts an export declares, so a corrupt count fails cleanly instead of allocating.
const MAX_FUNCTIONS: usize = 1 << 10;
const MAX_LOCALS: usize = 1 << 16;
const MAX_OPS: usize = 1 << 16;
const MAX_TERMS: usize = 1 << 10;

/// One crate's exported functions.
#[derive(Debug, Clone)]
pub struct Export {
    /// The export schema: 2 for straight-line functions, 3 when some function branches, 4 when some function
    /// has terms, 5 when some function nests a branch or calls.
    pub schema: u32,
    pub adapter_version: String,
    /// The compiler's `SOURCE_HASH`, which the adapter's reader matched against the `.rtm` header.
    pub compiler: CompilerHash,
    pub max_type_depth: u64,
    /// The crate's name, an identifier.
    pub crate_name: String,
    /// The Bazel label of the proved crate, `//<package>:<crate_name>`.
    pub target: String,
    /// At least one function, with distinct paths, in the order the export rule lists them.
    pub functions: Vec<Function>,
}

/// A Rattle compiler's `SOURCE_HASH`: 16 lowercase hex digits. Exports carry one, and `rattle/COMPILER_HASH`
/// pins the one every checked build must use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerHash(String);

impl FromStr for CompilerHash {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self> {
        if s.len() != 16 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            bail!("compiler hash `{s}` is not 16 lowercase hex digits");
        }
        Ok(Self(s.to_owned()))
    }
}

impl fmt::Display for CompilerHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl CompilerHash {
    /// The pin in `path` (`rattle/COMPILER_HASH`), surrounding whitespace aside.
    pub fn read_pin(path: &Path) -> Result<Self> {
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("could not read the compiler pin {}", path.display()))?;
        text.trim().parse().with_context(|| format!("{} is not a compiler pin", path.display()))
    }
}

impl Export {
    /// Refuses an export read by a compiler other than `pin`, which was read from `pin_path`.
    pub fn require_compiler(&self, pin: &CompilerHash, pin_path: &Path) -> Result<()> {
        if self.compiler != *pin {
            bail!("the export was read by compiler {}, but {} pins compiler {pin}", self.compiler, pin_path.display());
        }
        Ok(())
    }

    /// The Bazel package of `target`, e.g. `examples/counter`.
    pub fn package(&self) -> &str {
        let (package, _) = self.target[2..].rsplit_once(':').expect("checked when parsed");
        package
    }

    /// The exported function whose source name (the last path segment) is `name`.
    pub fn function(&self, name: &str) -> Option<&Function> {
        self.functions.iter().find(|f| f.name() == name)
    }
}

struct Lines<'a> {
    lines: std::iter::Enumerate<std::str::Split<'a, char>>,
    number: usize,
}

impl<'a> Lines<'a> {
    /// The next line's tokens after `keyword`.
    fn expect(&mut self, keyword: &str) -> Result<Vec<&'a str>> {
        let (i, line) = self.lines.next().ok_or_else(|| anyhow!("ended before `{keyword}`"))?;
        self.number = i + 1;
        if line.is_empty() || line.starts_with(' ') || line.ends_with(' ') || line.contains("  ") || line.contains('\r')
        {
            bail!("line {}: malformed spacing", self.number);
        }
        let mut words = line.split(' ');
        let first = words.next().expect("split yields at least one item");
        if first != keyword {
            bail!("line {}: expected `{keyword}`, found `{first}`", self.number);
        }
        Ok(words.collect())
    }

    fn exactly(&mut self, keyword: &str, n: usize) -> Result<Vec<&'a str>> {
        let words = self.expect(keyword)?;
        if words.len() != n {
            bail!("line {}: `{keyword}` takes {n} fields, found {}", self.number, words.len());
        }
        Ok(words)
    }
}

/// A canonical decimal: digits only, no sign and no leading zero.
pub fn decimal<T: FromStr>(s: &str) -> Result<T> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
        bail!("`{s}` is not a canonical decimal");
    }
    s.parse().map_err(|_| anyhow!("`{s}` is out of range"))
}

/// A count, at most `max`.
fn count(s: &str, max: usize, what: &str) -> Result<usize> {
    let n: usize = decimal(s)?;
    if n > max {
        bail!("{n} {what} is more than the {max} this translator reads");
    }
    Ok(n)
}

pub fn parse(text: &str) -> Result<Export> {
    let body = text.strip_suffix('\n').ok_or_else(|| anyhow!("the export must end with a newline"))?;
    let mut l = Lines { lines: body.split('\n').enumerate(), number: 0 };
    let result = parse_lines(&mut l);
    let line = l.number;
    result.with_context(|| format!("malformed export near line {line}"))
}

fn parse_lines(l: &mut Lines) -> Result<Export> {
    for (_, line) in l.lines.clone().take(2) {
        if let Some(word) =
            line.split(' ').nth(usize::from(line.starts_with("adapter "))).filter(|w| crate::legacy::is_legacy_id(w))
        {
            bail!("the export line `{line}` names `{word}`{}", crate::legacy::schema_note(word));
        }
    }
    let schema: u32 = decimal(l.exactly(MAGIC, 1)?[0])?;
    let Some((_, version)) = SCHEMAS.iter().find(|(s, _)| *s == schema) else {
        let known: Vec<String> = SCHEMAS.iter().map(|(s, _)| s.to_string()).collect();
        bail!("unsupported export schema {schema}; this translator reads schemas {}", known.join(", "));
    };
    let adapter = l.exactly("adapter", 2)?;
    if adapter[0] != ADAPTER || adapter[1] != *version {
        bail!("unsupported adapter `{} {}` for schema {schema}; expected {ADAPTER} {version}", adapter[0], adapter[1]);
    }
    let compiler: CompilerHash = l.exactly("compiler", 1)?[0].parse()?;
    let limits = l.exactly("limits", 2)?;
    if limits[0] != "max-type-depth" {
        bail!("unknown limit `{}`", limits[0]);
    }
    let max_type_depth = decimal(limits[1])?;
    let crate_name = l.exactly("crate", 1)?[0].to_owned();
    if !is_identifier(&crate_name) {
        bail!("crate name `{crate_name}` is not an identifier");
    }
    let target = l.exactly("target", 1)?[0].to_owned();
    check_target(&target, &crate_name)?;

    let f = count(l.exactly("functions", 1)?[0], MAX_FUNCTIONS, "functions")?;
    if f == 0 {
        bail!("the export has no functions");
    }
    let mut functions: Vec<Function> = Vec::new();
    for _ in 0..f {
        let function = parse_function(l, &crate_name, schema)?;
        if functions.iter().any(|g| g.path == function.path) {
            bail!("function {} is exported twice", function.qualified_name());
        }
        functions.push(function);
    }
    if l.lines.next().is_some() {
        bail!("data after the last function's `end`");
    }
    if schema == SCHEMA_BRANCHING && !functions.iter().any(Function::branches) {
        bail!("a schema 3 export has no branch; straight-line exports use schema 2");
    }
    if schema == SCHEMA_TERMS && !functions.iter().any(|f| f.generics.1 > 0) {
        bail!("a schema 4 export has no function with terms; it would be schema 2 or 3");
    }
    if schema == SCHEMA_NESTED && !functions.iter().any(|f| f.nests() || !f.callees().is_empty()) {
        bail!("a schema 5 export has no nested branch and no call; it would be schema 2, 3 or 4");
    }

    Ok(Export {
        schema,
        adapter_version: adapter[1].to_owned(),
        compiler,
        max_type_depth,
        crate_name,
        target,
        functions,
    })
}

/// `//<package>:<crate>` in the main repository, where each package segment is a plain directory name.
fn check_target(target: &str, crate_name: &str) -> Result<()> {
    let bad = || anyhow!("target `{target}` is not a label `//<package>:{crate_name}`");
    let (package, name) = target.strip_prefix("//").and_then(|t| t.rsplit_once(':')).ok_or_else(bad)?;
    let segment_ok = |s: &str| {
        !s.is_empty() && s != "." && s != ".." && s.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-.".contains(&b))
    };
    if name != crate_name || !package.split('/').all(segment_ok) {
        return Err(bad());
    }
    Ok(())
}

fn parse_function(l: &mut Lines, crate_name: &str, schema: u32) -> Result<Function> {
    let function = l.exactly("function", 2)?;
    let id: u64 = decimal(function[0])?;
    let path: Vec<String> = function[1].split("::").map(str::to_owned).collect();
    if path.len() < 2 || path[0] != crate_name {
        bail!("function `{}` is not an item of crate `{crate_name}`", function[1]);
    }
    if let Some(bad) = path.iter().find(|s| !is_identifier(s)) {
        bail!("function `{}` has a path segment `{bad}` that is not an identifier", function[1]);
    }
    if item_id(&path) != id {
        bail!("item id {id} does not match `{}` (expected {})", function[1], item_id(&path));
    }
    let who = function[1];
    parse_signature_and_body(l, path, id, schema).with_context(|| format!("in function {who}"))
}

fn parse_signature_and_body(l: &mut Lines, path: Vec<String>, item_id: u64, schema: u32) -> Result<Function> {
    let generics = l.exactly("generics", 2)?;
    let generics: (u32, u32) = (decimal(generics[0])?, decimal(generics[1])?);
    let types = if schema >= SCHEMA_TERMS { Types::Terms(term_table(l, generics.1)?) } else { Types::Plain };
    let types = &types;
    let entry_start = match l.exactly("entry", 1)?[0] {
        "start" => true,
        "resume" => false,
        other => bail!("unknown entry `{other}`"),
    };
    let params_line = l.expect("params")?;
    let (k, tys) = params_line.split_first().ok_or_else(|| anyhow!("`params` needs a count"))?;
    let k = count(k, MAX_LOCALS, "parameters")?;
    if tys.len() != k {
        bail!("`params` declares {k} types but lists {}", tys.len());
    }
    let params: Vec<Ty> = tys.iter().map(|t| types.parse(t)).collect::<Result<_>>()?;
    let result = types.parse(l.exactly("result", 1)?[0])?;

    let n = count(l.exactly("locals", 1)?[0], MAX_LOCALS, "locals")?;
    if n < k {
        bail!("{n} locals cannot hold {k} parameters");
    }
    let mut locals = Vec::with_capacity(n);
    for (i, id) in (0..n).zip(0..) {
        let w = l.exactly("local", 3)?;
        if decimal::<usize>(w[0])? != i {
            bail!("locals must be numbered in order; expected {i}, found {}", w[0]);
        }
        let param = match w[1] {
            "param" => true,
            "var" => false,
            other => bail!("unknown local kind `{other}`"),
        };
        if param != (i < k) {
            bail!("local {i} is `{}`, but the first {k} locals are the parameters", w[1]);
        }
        let ty = types.parse(w[2])?;
        if param && ty != params[i] {
            bail!("local {i} has type {ty}, but parameter {i} has type {}", params[i]);
        }
        locals.push(Local { id, param, ty });
    }

    let body = if schema == SCHEMA { flat_ops(l, types)? } else { branching_ops(l, types, schema == SCHEMA_NESTED)? };
    l.exactly("end", 0)?;
    Ok(Function { path, item_id, generics, entry_start, params, result, locals, body })
}

/// How a function's type spellings resolve: plainly (schemas 2 and 3), or through its term table (schemas 4
/// and 5).
enum Types {
    Plain,
    /// Each term's type, in table order.
    Terms(Vec<Ty>),
}

impl Types {
    fn parse(&self, name: &str) -> Result<Ty> {
        match self {
            Types::Plain => Ok(Ty::parse(name)),
            Types::Terms(_) if name == "term" => bail!("a schema 4 type names its term, as `term.<i>`; found `term`"),
            Types::Terms(terms) => match name.strip_prefix("term.") {
                Some(i) => {
                    let i: usize = decimal(i)?;
                    terms.get(i).cloned().ok_or_else(|| anyhow!("`{name}` is not in the {} terms", terms.len()))
                }
                None => Ok(Ty::parse(name)),
            },
        }
    }
}

/// Schema 4: `terms <t>` and t numbered `term` lines. A tuple's fields must be earlier terms.
fn term_table(l: &mut Lines, t: u32) -> Result<Vec<Ty>> {
    let declared = count(l.exactly("terms", 1)?[0], MAX_TERMS, "terms")?;
    if declared != t as usize {
        bail!("`terms` declares {declared}, but `generics` has {t}");
    }
    let mut terms: Vec<Ty> = Vec::with_capacity(declared);
    for i in 0..declared {
        let w = l.expect("term")?;
        let [index, kind, rest @ ..] = w.as_slice() else { bail!("`term` needs an index and a kind") };
        if decimal::<usize>(index)? != i {
            bail!("terms must be numbered in order; expected {i}, found {index}");
        }
        let ty = match (*kind, rest) {
            ("type", [name]) => Types::Plain.parse(name)?,
            ("tuple", [k, fields @ ..]) => {
                let k = count(k, MAX_TERMS, "tuple fields")?;
                if fields.len() != k {
                    bail!("term {i}: a tuple of {k} lists {} fields", fields.len());
                }
                let field = |f: &&str| -> Result<Ty> {
                    let j: usize = decimal(f)?;
                    if j >= i {
                        bail!("term {i}: field term {j} is not an earlier term");
                    }
                    Ok(terms[j].clone())
                };
                Ty::Tuple(fields.iter().map(field).collect::<Result<_>>()?)
            }
            ("unsupported", [variant]) => Ty::Other(format!("term.{i} ({variant})")),
            _ => bail!("term {i}: malformed `{}`", w[1..].join(" ")),
        };
        terms.push(ty);
    }
    Ok(terms)
}

/// Schema 2: `ops <m>` and m numbered lines.
fn flat_ops(l: &mut Lines, types: &Types) -> Result<Vec<Op>> {
    let m = count(l.exactly("ops", 1)?[0], MAX_OPS, "ops")?;
    let mut body = Vec::with_capacity(m);
    for j in 0..m {
        let rest = op_line(l, &j.to_string())?;
        body.push(op(&rest, types, false).with_context(|| format!("in op {j}"))?);
    }
    Ok(body)
}

/// Schemas 3 to 5: `ops <m> <s>`, m top-level ops, each `cond` followed by its arms, s lines in all. Only
/// schema 5 (`nested`) has branches inside arms, calls and extracts.
fn branching_ops(l: &mut Lines, types: &Types, nested: bool) -> Result<Vec<Op>> {
    let w = l.exactly("ops", 2)?;
    let m = count(w[0], MAX_OPS, "ops")?;
    let s = count(w[1], MAX_OPS, "op lines")?;
    let mut r = Reader { types, nested, declared: s, lines: 0 };
    let mut body = Vec::with_capacity(m);
    for j in 0..m {
        body.push(r.numbered(l, &j.to_string(), true)?);
    }
    if r.lines != s {
        bail!("`ops` declares {s} op lines but the body has {}", r.lines);
    }
    Ok(body)
}

/// Reads the op lines of one branching body, counting them against the `s` that `ops` declares.
struct Reader<'t> {
    types: &'t Types,
    nested: bool,
    declared: usize,
    lines: usize,
}

impl Reader<'_> {
    /// The op numbered `path` and, if it is a branch, its arms. A branch inside an arm only in schema 5.
    fn numbered(&mut self, l: &mut Lines, path: &str, top: bool) -> Result<Op> {
        let rest = op_line(l, path)?;
        self.lines += 1;
        if self.lines > self.declared {
            bail!("more op lines than the {} that `ops` declares", self.declared);
        }
        if rest.first() != Some(&"cond") || !(top || self.nested) {
            return op(&rest, self.types, self.nested).with_context(|| format!("in op {path}"));
        }
        // Each arm line names its own path, so only the branch's own line gets this context.
        let (test, n, p) = cond_header(&rest[1..], self.types).with_context(|| format!("in op {path}"))?;
        let left = self.declared - self.lines;
        if n + p > left {
            bail!("in op {path}: its arms have {} ops, more than the {left} op lines that `ops` leaves", n + p);
        }
        let then_ops = (0..n).map(|k| self.numbered(l, &format!("{path}.then.{k}"), false)).collect::<Result<_>>()?;
        let else_ops = (0..p).map(|k| self.numbered(l, &format!("{path}.else.{k}"), false)).collect::<Result<_>>()?;
        Ok(Op::Cond { test, then_ops, else_ops })
    }
}

/// The test and arm lengths of `cond <operand> then <n> else <p>`.
fn cond_header(w: &[&str], types: &Types) -> Result<(Operand, usize, usize)> {
    let mut t = Tokens(w.iter(), types);
    let test = operand(&mut t)?;
    let mut arm_len = |keyword: &str| -> Result<usize> {
        let found = t.next()?;
        if found != keyword {
            bail!("expected `{keyword}`, found `{found}`");
        }
        count(t.next()?, MAX_OPS, "arm ops")
    };
    let (n, p) = (arm_len("then")?, arm_len("else")?);
    if let Some(extra) = t.0.next() {
        bail!("unexpected `{extra}`");
    }
    Ok((test, n, p))
}

/// The fields of the next `op` line, after checking that its index is exactly `path`.
fn op_line<'a>(l: &mut Lines<'a>, path: &str) -> Result<Vec<&'a str>> {
    let w = l.expect("op")?;
    let (index, rest) = w.split_first().ok_or_else(|| anyhow!("`op` needs an index"))?;
    if *index != path {
        bail!("ops must be numbered in order; expected {path}, found {index}");
    }
    Ok(rest.to_vec())
}

/// One op. `nested` (schema 5) also reads `call` and `extract`.
fn op(w: &[&str], types: &Types, nested: bool) -> Result<Op> {
    let mut t = Tokens(w.iter(), types);
    let op = match t.next()? {
        "return" => Op::Return { value: operand(&mut t)? },
        "call" if nested => {
            let dst: LocalId = decimal(t.next()?)?;
            let callee: u64 = decimal(t.next()?)?;
            let k = count(t.next()?, MAX_LOCALS, "arguments")?;
            let args = (0..k).map(|_| operand(&mut t)).collect::<Result<_>>()?;
            Op::Call { dst, callee, args }
        }
        "unsupported" => Op::Unsupported {
            what: match t.next()? {
                "Call" => Unsupported::Call,
                variant => Unsupported::Statement(variant.to_owned()),
            },
        },
        "assign" => {
            let dst: LocalId = decimal(t.next()?)?;
            match t.next()? {
                "operand" => Op::Copy { dst, src: operand(&mut t)? },
                "unsupported" => Op::Unsupported { what: Unsupported::Rvalue(t.next()?.to_owned()) },
                "binary" => {
                    let spelling = t.next()?;
                    let op = BinOp::parse(spelling).ok_or_else(|| anyhow!("unknown binary operator `{spelling}`"))?;
                    let mode = match (t.next()?, op.has_mode()) {
                        ("-", false) => None,
                        (m, true) => Some(Mode::parse(m).ok_or_else(|| anyhow!("unknown mode `{m}`"))?),
                        (m, false) => bail!("`{op}` takes no mode, found `{m}`"),
                    };
                    let ty = types.parse(t.next()?)?;
                    let (lhs, rhs) = (operand(&mut t)?, operand(&mut t)?);
                    Op::Binary { dst, op, mode, ty, lhs, rhs }
                }
                "construct" if matches!(types, Types::Terms(_)) => {
                    let ty = types.parse(t.next()?)?;
                    let variant: u32 = decimal(t.next()?)?;
                    let k = count(t.next()?, MAX_TERMS, "fields")?;
                    let fields = (0..k).map(|_| operand(&mut t)).collect::<Result<_>>()?;
                    Op::Construct { dst, ty, variant, fields }
                }
                "extract" if nested => {
                    let src = operand(&mut t)?;
                    let (variant, field) = (decimal(t.next()?)?, decimal(t.next()?)?);
                    Op::Extract { dst, src, variant, field }
                }
                other => bail!("unknown rvalue form `{other}`"),
            }
        }
        other => bail!("unknown op `{other}`"),
    };
    if let Some(extra) = t.0.next() {
        bail!("unexpected `{extra}`");
    }
    Ok(op)
}

struct Tokens<'a, 'b>(std::slice::Iter<'b, &'a str>, &'b Types);

impl<'a> Tokens<'a, '_> {
    fn next(&mut self) -> Result<&'a str> {
        self.0.next().copied().ok_or_else(|| anyhow!("too few fields"))
    }
}

fn operand(t: &mut Tokens) -> Result<Operand> {
    Ok(match t.next()? {
        "copy" => Operand::Local(decimal(t.next()?)?),
        "const" | "wide-const" => {
            let ty = t.1.parse(t.next()?)?;
            Operand::Const { ty, bits: decimal(t.next()?)? }
        }
        other => bail!("unknown operand `{other}`"),
    })
}

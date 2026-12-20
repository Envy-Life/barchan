//! Reads the adapter's export of a crate's functions (schemas `rattle-evm-mir 2` and `3`).
//!
//! The adapter (`rattle/export/src/main.rt`, a Rattle program linking the pinned compiler's own MIR reader)
//! prints a strict line format. This parser consumes every line exactly, in order, and rejects unknown
//! keywords, extra tokens and trailing data. It checks the encoding and the items' identity; translation
//! policy is in `validate.rs`.
//!
//! ```text
//! rattle-evm-mir 2
//! adapter rattle-evm-export 0.2.0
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

use std::str::FromStr;

use anyhow::{Context, Result, anyhow, bail};

use crate::mir::ir::{BinOp, Function, Local, LocalId, Mode, Op, Operand, Ty, is_identifier, item_id};

pub const MAGIC: &str = "rattle-evm-mir";
/// The schema of an export whose functions are all straight-line.
pub const SCHEMA: u32 = 2;
/// The schema of an export in which some function has a top-level branch (RFC 0004).
pub const SCHEMA_BRANCHING: u32 = 3;
pub const ADAPTER: &str = "rattle-evm-export";
/// Each schema this translator reads, paired with the one adapter version that writes it.
pub const SCHEMAS: &[(u32, &str)] = &[(SCHEMA, "0.2.0"), (SCHEMA_BRANCHING, "0.3.0")];

/// Upper bounds on the counts an export declares, so a corrupt count fails cleanly instead of allocating.
const MAX_FUNCTIONS: usize = 1 << 10;
const MAX_LOCALS: usize = 1 << 16;
const MAX_OPS: usize = 1 << 16;

/// One crate's exported functions.
#[derive(Debug, Clone)]
pub struct Export {
    /// The export schema: 2 for straight-line functions, 3 when some function branches.
    pub schema: u32,
    pub adapter_version: String,
    /// The compiler's `SOURCE_HASH`, which the adapter's reader matched against the `.rtm` header.
    pub compiler: String,
    pub max_type_depth: u64,
    /// The crate's name, an identifier.
    pub crate_name: String,
    /// The Bazel label of the proved crate, `//<package>:<crate_name>`.
    pub target: String,
    /// At least one function, with distinct paths, in the order the export rule lists them.
    pub functions: Vec<Function>,
}

impl Export {
    /// The Bazel package of `target`, e.g. `examples/counter`.
    pub fn package(&self) -> &str {
        let (package, _) = self.target[2..].rsplit_once(':').expect("checked when parsed");
        package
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
    let schema: u32 = decimal(l.exactly(MAGIC, 1)?[0])?;
    let Some((_, version)) = SCHEMAS.iter().find(|(s, _)| *s == schema) else {
        let known: Vec<String> = SCHEMAS.iter().map(|(s, _)| s.to_string()).collect();
        bail!("unsupported export schema {schema}; this translator reads schemas {}", known.join(" and "));
    };
    let adapter = l.exactly("adapter", 2)?;
    if adapter[0] != ADAPTER || adapter[1] != *version {
        bail!("unsupported adapter `{} {}` for schema {schema}; expected {ADAPTER} {version}", adapter[0], adapter[1]);
    }
    let compiler = l.exactly("compiler", 1)?[0];
    if compiler.len() != 16 || !compiler.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        bail!("compiler hash `{compiler}` is not 16 lowercase hex digits");
    }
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

    Ok(Export {
        schema,
        adapter_version: adapter[1].to_owned(),
        compiler: compiler.to_owned(),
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
    let generics = (decimal(generics[0])?, decimal(generics[1])?);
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
    let params: Vec<Ty> = tys.iter().map(|t| Ty::parse(t)).collect();
    let result = Ty::parse(l.exactly("result", 1)?[0]);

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
        let ty = Ty::parse(w[2]);
        if param && ty != params[i] {
            bail!("local {i} has type {ty}, but parameter {i} has type {}", params[i]);
        }
        locals.push(Local { id, param, ty });
    }

    let body = if schema == SCHEMA { flat_ops(l)? } else { branching_ops(l)? };
    l.exactly("end", 0)?;
    Ok(Function { path, item_id, generics, entry_start, params, result, locals, body })
}

/// Schema 2: `ops <m>` and m numbered lines.
fn flat_ops(l: &mut Lines) -> Result<Vec<Op>> {
    let m = count(l.exactly("ops", 1)?[0], MAX_OPS, "ops")?;
    let mut body = Vec::with_capacity(m);
    for j in 0..m {
        let rest = op_line(l, &j.to_string())?;
        body.push(op(&rest).with_context(|| format!("in op {j}"))?);
    }
    Ok(body)
}

/// Schema 3: `ops <m> <s>`, m top-level ops, each `cond` followed by its arms, s lines in all.
fn branching_ops(l: &mut Lines) -> Result<Vec<Op>> {
    let w = l.exactly("ops", 2)?;
    let m = count(w[0], MAX_OPS, "ops")?;
    let s = count(w[1], MAX_OPS, "op lines")?;
    let mut lines = 0usize;
    let mut body = Vec::with_capacity(m);
    for j in 0..m {
        let rest = op_line(l, &j.to_string())?;
        lines += 1;
        if rest.first() == Some(&"cond") {
            // Each arm line names its own path, so only the branch's own line gets this context.
            let (test, n, p) = cond_header(&rest[1..]).with_context(|| format!("in op {j}"))?;
            let left = s.saturating_sub(lines);
            if n + p > left {
                bail!("in op {j}: its arms have {} ops, more than the {left} op lines that `ops` leaves", n + p);
            }
            let then_ops = arm(l, j, "then", n)?;
            let else_ops = arm(l, j, "else", p)?;
            lines += n + p;
            body.push(Op::Cond { test, then_ops, else_ops });
        } else {
            body.push(op(&rest).with_context(|| format!("in op {j}"))?);
        }
        if lines > s {
            bail!("more op lines than the {s} that `ops` declares");
        }
    }
    if lines != s {
        bail!("`ops` declares {s} op lines but the body has {lines}");
    }
    Ok(body)
}

/// The test and arm lengths of `cond <operand> then <n> else <p>`.
fn cond_header(w: &[&str]) -> Result<(Operand, usize, usize)> {
    let mut t = Tokens(w.iter());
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

/// The `len` lines of branch `j`'s arm `name` (`then` or `else`), numbered `<j>.<name>.<k>`.
fn arm(l: &mut Lines, j: usize, name: &str, len: usize) -> Result<Vec<Op>> {
    let mut ops = Vec::with_capacity(len);
    for k in 0..len {
        let path = format!("{j}.{name}.{k}");
        let rest = op_line(l, &path)?;
        ops.push(op(&rest).with_context(|| format!("in op {path}"))?);
    }
    Ok(ops)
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

fn op(w: &[&str]) -> Result<Op> {
    let mut t = Tokens(w.iter());
    let op = match t.next()? {
        "return" => Op::Return { value: operand(&mut t)? },
        "unsupported" => Op::Unsupported { what: format!("statement {}", t.next()?) },
        "assign" => {
            let dst: LocalId = decimal(t.next()?)?;
            match t.next()? {
                "operand" => Op::Copy { dst, src: operand(&mut t)? },
                "unsupported" => Op::Unsupported { what: format!("rvalue {}", t.next()?) },
                "binary" => {
                    let spelling = t.next()?;
                    let op = BinOp::parse(spelling).ok_or_else(|| anyhow!("unknown binary operator `{spelling}`"))?;
                    let mode = match (t.next()?, op.has_mode()) {
                        ("-", false) => None,
                        (m, true) => Some(Mode::parse(m).ok_or_else(|| anyhow!("unknown mode `{m}`"))?),
                        (m, false) => bail!("`{op}` takes no mode, found `{m}`"),
                    };
                    let ty = Ty::parse(t.next()?);
                    let (lhs, rhs) = (operand(&mut t)?, operand(&mut t)?);
                    Op::Binary { dst, op, mode, ty, lhs, rhs }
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

struct Tokens<'a, 'b>(std::slice::Iter<'b, &'a str>);

impl<'a> Tokens<'a, '_> {
    fn next(&mut self) -> Result<&'a str> {
        self.0.next().copied().ok_or_else(|| anyhow!("too few fields"))
    }
}

fn operand(t: &mut Tokens) -> Result<Operand> {
    Ok(match t.next()? {
        "copy" => Operand::Local(decimal(t.next()?)?),
        "const" | "wide-const" => {
            let ty = Ty::parse(t.next()?);
            Operand::Const { ty, bits: decimal(t.next()?)? }
        }
        other => bail!("unknown operand `{other}`"),
    })
}

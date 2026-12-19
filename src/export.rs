//! Reads the adapter's export of one MIR function (schema `rattle-evm-mir 1`).
//!
//! The adapter (`rattle/export`, a Rattle program linking the pinned compiler's own MIR reader) prints a
//! strict line format. This parser consumes every line exactly, in order, and rejects unknown keywords,
//! extra tokens and trailing data. It checks structure only; translation policy is in `validate.rs`.
//!
//! ```text
//! rattle-evm-mir 1
//! adapter rattle-evm-export 0.1.0
//! compiler <16 hex: the compiler SOURCE_HASH from the .rtm header>
//! limits max-type-depth <n>
//! crate <name>
//! function <item id, decimal u64> <crate>::<path>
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

use crate::ir::{Function, Local, LocalId, Mode, Op, Operand, Ty, item_id};
use anyhow::{Context, Result, anyhow, bail};

pub const MAGIC: &str = "rattle-evm-mir";
pub const SCHEMA: u32 = 1;
pub const ADAPTER: &str = "rattle-evm-export";
pub const ADAPTER_VERSIONS: &[&str] = &["0.1.0"];

#[derive(Debug, Clone)]
pub struct Export {
    pub adapter_version: String,
    /// The compiler's `SOURCE_HASH`, which the adapter's reader matched against the `.rtm` header.
    pub compiler: String,
    pub max_type_depth: u64,
    pub function: Function,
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
        if line.is_empty() || line.starts_with(' ') || line.ends_with(' ') || line.contains("  ") || line.contains('\r') {
            bail!("line {}: malformed spacing", self.number);
        }
        let mut words = line.split(' ');
        let first = words.next().unwrap();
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

fn number<T: std::str::FromStr>(s: &str) -> Result<T> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
        bail!("`{s}` is not a canonical decimal");
    }
    s.parse().map_err(|_| anyhow!("`{s}` is out of range"))
}

pub fn parse(text: &str) -> Result<Export> {
    let body = text.strip_suffix('\n').ok_or_else(|| anyhow!("the export must end with a newline"))?;
    let mut l = Lines { lines: body.split('\n').enumerate(), number: 0 };
    let result = parse_lines(&mut l);
    let line = l.number;
    result.with_context(|| format!("malformed export near line {line}"))
}

fn parse_lines(l: &mut Lines) -> Result<Export> {
    let schema = l.exactly(MAGIC, 1)?;
    if number::<u32>(schema[0])? != SCHEMA {
        bail!("unsupported export schema {}; this translator reads schema {SCHEMA}", schema[0]);
    }
    let adapter = l.exactly("adapter", 2)?;
    if adapter[0] != ADAPTER || !ADAPTER_VERSIONS.contains(&adapter[1]) {
        bail!("unsupported adapter `{} {}`; expected {ADAPTER} {ADAPTER_VERSIONS:?}", adapter[0], adapter[1]);
    }
    let compiler = l.exactly("compiler", 1)?[0];
    if compiler.len() != 16 || !compiler.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        bail!("compiler hash `{compiler}` is not 16 lowercase hex digits");
    }
    let limits = l.exactly("limits", 2)?;
    if limits[0] != "max-type-depth" {
        bail!("unknown limit `{}`", limits[0]);
    }
    let max_type_depth = number(limits[1])?;
    let crate_name = l.exactly("crate", 1)?[0].to_owned();

    let function = l.exactly("function", 2)?;
    let id: u64 = number(function[0])?;
    let path: Vec<String> = function[1].split("::").map(str::to_owned).collect();
    if path.len() < 2 || path.iter().any(String::is_empty) || path[0] != crate_name {
        bail!("function `{}` is not an item of crate `{crate_name}`", function[1]);
    }
    if item_id(&path) != id {
        bail!("item id {id} does not match `{}` (expected {})", function[1], item_id(&path));
    }

    let generics = l.exactly("generics", 2)?;
    let generics = (number(generics[0])?, number(generics[1])?);
    let entry_start = match l.exactly("entry", 1)?[0] {
        "start" => true,
        "resume" => false,
        other => bail!("unknown entry `{other}`"),
    };
    let params_line = l.expect("params")?;
    let (k, tys) = params_line.split_first().ok_or_else(|| anyhow!("`params` needs a count"))?;
    let k: usize = number(k)?;
    if tys.len() != k {
        bail!("`params` declares {k} types but lists {}", tys.len());
    }
    let params: Vec<Ty> = tys.iter().map(|t| Ty::parse(t)).collect();
    let result = Ty::parse(l.exactly("result", 1)?[0]);

    let n: usize = number(l.exactly("locals", 1)?[0])?;
    let mut locals = Vec::with_capacity(n);
    #[allow(clippy::needless_range_loop)] // i is also the local's id
    for i in 0..n {
        let w = l.exactly("local", 3)?;
        if number::<usize>(w[0])? != i {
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
        locals.push(Local { id: i as LocalId, param, ty });
    }
    if n < k {
        bail!("{n} locals cannot hold {k} parameters");
    }

    let m: usize = number(l.exactly("ops", 1)?[0])?;
    let mut body = Vec::with_capacity(m);
    for j in 0..m {
        let w = l.expect("op")?;
        let (index, rest) = w.split_first().ok_or_else(|| anyhow!("`op` needs an index"))?;
        if number::<usize>(index)? != j {
            bail!("ops must be numbered in order; expected {j}, found {index}");
        }
        body.push(op(rest).with_context(|| format!("in op {j}"))?);
    }
    l.exactly("end", 0)?;
    if l.lines.next().is_some() {
        bail!("data after `end`");
    }

    Ok(Export {
        adapter_version: adapter[1].to_owned(),
        compiler: compiler.to_owned(),
        max_type_depth,
        function: Function { crate_name, path, item_id: id, generics, entry_start, params, result, locals, body },
    })
}

fn op(w: &[&str]) -> Result<Op> {
    let mut t = Tokens(w.iter());
    let op = match t.next()? {
        "return" => Op::Return { value: operand(&mut t)? },
        "unsupported" => Op::Unsupported { what: format!("statement {}", t.next()?) },
        "assign" => {
            let dst: LocalId = number(t.next()?)?;
            match t.next()? {
                "operand" => Op::Copy { dst, src: operand(&mut t)? },
                "unsupported" => Op::Unsupported { what: format!("rvalue {}", t.next()?) },
                "binary" => {
                    let binop = t.next()?;
                    let mode = match t.next()? {
                        "strict" => Some(Mode::Strict),
                        "wrapping" => Some(Mode::Wrapping),
                        "saturating" => Some(Mode::Saturating),
                        "any-nan" => Some(Mode::AnyNan),
                        "-" => None,
                        other => bail!("unknown mode `{other}`"),
                    };
                    let ty = Ty::parse(t.next()?);
                    let (lhs, rhs) = (operand(&mut t)?, operand(&mut t)?);
                    match (binop, mode) {
                        ("add", Some(mode)) => Op::Add { dst, ty, mode, lhs, rhs },
                        ("add", None) => bail!("`add` needs a mode"),
                        (other, _) => Op::Unsupported { what: format!("binary operator `{other}` on {ty}") },
                    }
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
        "copy" => Operand::Local(number(t.next()?)?),
        "const" | "wide-const" => {
            let ty = Ty::parse(t.next()?);
            Operand::Const { ty, bits: number(t.next()?)? }
        }
        other => bail!("unknown operand `{other}`"),
    })
}

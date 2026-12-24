//! The annotated Yul of a map as a tree that `replay` can run, with the mark of each statement and call.
//!
//! This reads only text that the generators wrote, so it knows no more of Yul than they use.

use std::collections::HashMap;

use anyhow::{Context, Result, bail, ensure};

use super::op::opcode;
use super::trace::Word;

/// One code block. The first function is the code outside all others.
#[derive(Debug, Default)]
pub struct Block {
    pub functions: Vec<Function>,
    owners: HashMap<usize, usize>,
}

#[derive(Debug, Default)]
pub struct Function {
    pub name: String,
    /// By the index in `variables`, as everywhere below.
    pub params: Vec<usize>,
    pub results: Vec<usize>,
    /// Two variables of one name are never live together, so they share a place.
    pub variables: Vec<String>,
    pub body: Vec<Statement>,
}

#[derive(Debug)]
pub struct Statement {
    /// The number of the mark that the code has.
    pub mark: Option<usize>,
    pub kind: Kind,
}

#[derive(Debug)]
pub enum Kind {
    Block(Vec<Statement>),
    If(Expr, Vec<Statement>),
    Switch {
        on: Expr,
        cases: Vec<(Word, Vec<Statement>)>,
        default: Vec<Statement>,
    },
    For {
        init: Vec<Statement>,
        condition: Expr,
        post: Vec<Statement>,
        body: Vec<Statement>,
    },
    /// Without a value the variables become zero.
    Assign(Vec<usize>, Option<Expr>),
    Do(Expr),
    Break,
    Continue,
    Leave,
}

#[derive(Debug)]
pub enum Expr {
    Variable(usize),
    Literal(Word),
    /// The name of an object or an immutable.
    Text(String),
    Call(Call),
}

#[derive(Debug)]
pub struct Call {
    pub mark: Option<usize>,
    pub callee: Callee,
    pub args: Vec<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Callee {
    /// An index in `Block::functions`.
    Function(usize),
    /// An opcode.
    Instruction(u8),
    MemoryGuard,
    DataSize,
    DataOffset,
    DataCopy,
    LoadImmutable,
    SetImmutable,
}

impl Block {
    /// The name of the function that `mark` is in. It is empty for code outside all functions.
    pub fn owner(&self, mark: usize) -> Option<&str> {
        self.owners.get(&mark).map(|f| self.functions[*f].name.as_str())
    }
}

/// The creation and runtime blocks of `yul`, whose outermost object they belong to.
pub fn parse(yul: &str) -> Result<[Block; 2]> {
    let mut p = Parser { tokens: tokens(yul)?, at: 0, functions: HashMap::new(), names: HashMap::new() };
    p.expect("object")?;
    p.next()?;
    p.expect("{")?;
    p.expect("code")?;
    let creation = p.block_of_code()?;
    p.expect("object")?;
    ensure!(p.next()?.text == "\"Runtime\"", "the runtime object does not come first");
    p.expect("{")?;
    p.expect("code")?;
    Ok([creation, p.block_of_code()?])
}

#[derive(Debug, Clone)]
struct Token {
    text: String,
    /// The mark that holds here.
    mark: Option<usize>,
}

fn tokens(yul: &str) -> Result<Vec<Token>> {
    let mut out = vec![];
    let mut mark = None;
    let mut rest = yul;
    let word = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '.');
    while let Some(first) = rest.chars().next() {
        let length = if rest.starts_with("//") {
            let end = rest.find('\n').unwrap_or(rest.len());
            mark = marked(rest[..end].strip_prefix("///")).or(mark);
            end
        } else if rest.starts_with("/*") {
            let end = rest.find("*/").context("a comment does not end")? + 2;
            mark = marked(rest[..end].strip_prefix("/**")).or(mark);
            end
        } else if first.is_whitespace() {
            first.len_utf8()
        } else {
            let length = if first == '"' {
                rest[1..].find('"').context("a string does not end")? + 2
            } else if word(first) {
                rest.find(|c| !word(c)).unwrap_or(rest.len())
            } else if rest.starts_with(":=") || rest.starts_with("->") {
                2
            } else {
                first.len_utf8()
            };
            out.push(Token { text: rest[..length].to_owned(), mark });
            length
        };
        rest = &rest[length..];
    }
    Ok(out)
}

/// The number in a comment that is a mark.
fn marked(comment: Option<&str>) -> Option<usize> {
    comment?.trim_start().strip_prefix("@src 0:")?.split(':').next()?.parse().ok()
}

/// The word that a number writes.
fn literal(text: &str) -> Option<Word> {
    let digits = match text.strip_prefix("0x") {
        Some(hex) => hex.to_owned(),
        None => num_bigint::BigUint::parse_bytes(text.as_bytes(), 10)?.to_str_radix(16),
    };
    let mut out = [0; 32];
    if digits.len() > 64 {
        return None;
    }
    hex::decode_to_slice(format!("{digits:0>64}"), &mut out).ok()?;
    Some(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    /// The functions of the block by name, and the variables of the function being read.
    functions: HashMap<String, usize>,
    names: HashMap<String, usize>,
}

impl Parser {
    fn peek(&self) -> &str {
        self.tokens.get(self.at).map_or("", |t| t.text.as_str())
    }

    fn next(&mut self) -> Result<Token> {
        let token = self.tokens.get(self.at).cloned().context("the Yul ends early")?;
        self.at += 1;
        Ok(token)
    }

    fn expect(&mut self, text: &str) -> Result<Token> {
        let token = self.next()?;
        ensure!(token.text == text, "expected `{text}` in the Yul and found `{}`", token.text);
        Ok(token)
    }

    fn take(&mut self, text: &str) -> bool {
        let found = self.peek() == text;
        self.at += usize::from(found);
        found
    }

    fn block_of_code(&mut self) -> Result<Block> {
        // A call may come before its function, so all names come first.
        self.functions.clear();
        let mut depth = 0;
        for (i, token) in self.tokens[self.at..].iter().enumerate() {
            match token.text.as_str() {
                "{" => depth += 1,
                "}" => depth -= 1,
                "function" => {
                    let name = self.tokens.get(self.at + i + 1).context("the Yul ends early")?.text.clone();
                    let index = self.functions.len() + 1;
                    ensure!(self.functions.insert(name.clone(), index).is_none(), "`{name}` is in the Yul twice");
                }
                _ => {}
            }
            if depth == 0 {
                break;
            }
        }
        let count = self.functions.len() + 1;
        let mut block = Block { functions: vec![], owners: HashMap::new() };
        block.functions.resize_with(count, Function::default);
        self.function(&mut block, 0, vec![], vec![])?;
        Ok(block)
    }

    /// The body of the function `index`.
    fn function(&mut self, block: &mut Block, index: usize, params: Vec<usize>, results: Vec<usize>) -> Result<()> {
        let body = self.block(block, index)?;
        let mut variables = vec![String::new(); self.names.len()];
        for (name, i) in self.names.drain() {
            variables[i] = name;
        }
        let name = self.functions.iter().find(|(_, i)| **i == index).map_or(String::new(), |(name, _)| name.clone());
        block.functions[index] = Function { name, params, results, variables, body };
        Ok(())
    }

    fn block(&mut self, block: &mut Block, function: usize) -> Result<Vec<Statement>> {
        let start = self.at;
        self.expect("{")?;
        let mut out = vec![];
        while !self.take("}") {
            out.extend(self.statement(block, function)?);
        }
        for mark in self.tokens[start..self.at].iter().filter_map(|t| t.mark) {
            // An inner function has claimed its own marks by now.
            block.owners.entry(mark).or_insert(function);
        }
        Ok(out)
    }

    fn variable(&mut self, name: String) -> usize {
        let next = self.names.len();
        *self.names.entry(name).or_insert(next)
    }

    fn variables(&mut self) -> Result<Vec<usize>> {
        let mut out = vec![];
        loop {
            let name = self.next()?.text;
            let named = name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
            ensure!(named, "expected a variable in the Yul and found `{name}`");
            out.push(self.variable(name));
            if !self.take(",") {
                return Ok(out);
            }
        }
    }

    /// The next statement. A function goes to `block` instead.
    fn statement(&mut self, block: &mut Block, function: usize) -> Result<Option<Statement>> {
        let mark = self.tokens.get(self.at).and_then(|t| t.mark);
        let kind = match self.peek() {
            "{" => Kind::Block(self.block(block, function)?),
            "function" => {
                self.next()?;
                let name = self.next()?.text;
                let index = self.functions[&name];
                let outer = std::mem::take(&mut self.names);
                self.expect("(")?;
                let params = if self.peek() == ")" { vec![] } else { self.variables()? };
                self.expect(")")?;
                let results = if self.take("->") { self.variables()? } else { vec![] };
                block.owners.extend(mark.map(|m| (m, index)));
                self.function(block, index, params, results)?;
                self.names = outer;
                return Ok(None);
            }
            "if" => {
                self.next()?;
                Kind::If(self.expression()?, self.block(block, function)?)
            }
            "switch" => {
                self.next()?;
                let on = self.expression()?;
                let mut cases = vec![];
                while self.take("case") {
                    let label = self.next()?.text;
                    let value = literal(&label).with_context(|| format!("`case {label}` in the Yul"))?;
                    cases.push((value, self.block(block, function)?));
                }
                let default = if self.take("default") { self.block(block, function)? } else { vec![] };
                Kind::Switch { on, cases, default }
            }
            "for" => {
                self.next()?;
                let init = self.block(block, function)?;
                let condition = self.expression()?;
                let post = self.block(block, function)?;
                Kind::For { init, condition, post, body: self.block(block, function)? }
            }
            "let" => {
                self.next()?;
                let names = self.variables()?;
                Kind::Assign(names, if self.take(":=") { Some(self.expression()?) } else { None })
            }
            word @ ("break" | "continue" | "leave") => {
                let kind = match word {
                    "break" => Kind::Break,
                    "continue" => Kind::Continue,
                    _ => Kind::Leave,
                };
                self.next()?;
                kind
            }
            _ if self.tokens.get(self.at + 1).is_some_and(|t| t.text == "(") => Kind::Do(self.expression()?),
            _ => {
                let names = self.variables()?;
                self.expect(":=")?;
                Kind::Assign(names, Some(self.expression()?))
            }
        };
        Ok(Some(Statement { mark, kind }))
    }

    fn expression(&mut self) -> Result<Expr> {
        let Token { text, mark } = self.next()?;
        if !self.take("(") {
            let first = text.chars().next().unwrap_or_default();
            return Ok(match first {
                '"' => Expr::Text(text.trim_matches('"').to_owned()),
                _ if first.is_ascii_digit() => {
                    Expr::Literal(literal(&text).with_context(|| format!("`{text}` in the Yul is no word"))?)
                }
                _ if first.is_ascii_alphabetic() || first == '_' => Expr::Variable(self.variable(text)),
                _ => bail!("expected an expression in the Yul and found `{text}`"),
            });
        }
        let mut args = vec![];
        while !self.take(")") {
            args.push(self.expression()?);
            self.take(",");
        }
        let callee = match (self.functions.get(&text), text.as_str()) {
            (Some(index), _) => Callee::Function(*index),
            (_, "memoryguard") => Callee::MemoryGuard,
            (_, "datasize") => Callee::DataSize,
            (_, "dataoffset") => Callee::DataOffset,
            (_, "datacopy") => Callee::DataCopy,
            (_, "loadimmutable") => Callee::LoadImmutable,
            (_, "setimmutable") => Callee::SetImmutable,
            _ => {
                let op = opcode(&text.to_ascii_uppercase());
                Callee::Instruction(op.with_context(|| format!("the Yul calls `{text}`, which nothing defines"))?)
            }
        };
        Ok(Expr::Call(Call { mark, callee, args }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const YUL: &str = r#"/// @use-src 0:"a.yul"
object "A" {
    code {
        /// @src 0:0:1
        if callvalue() { revert(0, 0) }
    }
    /// @use-src 0:"a.yul"
    object "Runtime" {
        code {
            { /** @src 0:1:2 */ sstore(0, /** @src 0:4:5 */ fn$A$f(1)) }

            // A.f (a:1)
            /** @src 0:6:7 */ function fn$A$f(v) -> r {
                /** @src 0:7:8 */ let a, b := helper(v)
                { let c := 258 }
                /** @src 0:14:15 */ r := a
            }
            /// @src 0:15:16
            function helper(a) -> r, s { }
        }
    }
}
"#;

    #[test]
    fn functions_marks_and_variables_are_found() {
        let [creation, runtime] = parse(YUL).unwrap();
        assert_eq!(creation.functions.len(), 1);
        let [main, f, helper] = runtime.functions.as_slice() else { panic!("{runtime:?}") };
        assert_eq!([&main.name, &f.name, &helper.name], ["", "fn$A$f", "helper"]);
        assert_eq!((&f.params, &f.results, f.variables.join(" ")), (&vec![0], &vec![1], "v r a b c".to_owned()));
        assert_eq!((helper.params.len(), helper.results.len()), (1, 2));
        let Kind::Assign(to, Some(Expr::Call(call))) = &f.body[0].kind else { panic!("{f:?}") };
        assert_eq!((to.as_slice(), f.body[0].mark, call.callee), ([2, 3].as_slice(), Some(7), Callee::Function(2)));
        let owners = [1, 4, 6, 14, 15].map(|m| runtime.owner(m));
        assert_eq!(owners, [Some(""), Some(""), Some("fn$A$f"), Some("fn$A$f"), Some("helper")]);
        assert_eq!(literal("258"), literal("0x0102"));
    }

    #[test]
    fn unknown_text_is_an_error() {
        let bad =
            ["object \"A\" { code { let } }", "object \"A\" { code { /* } }", "object \"A\" { code { surprise(1) } }"];
        for bad in ["", "object \"A\" {"].into_iter().chain(bad) {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
}

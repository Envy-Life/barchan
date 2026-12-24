//! The natural-number part of AnTT that contracts for EVM functions use, evaluated at a counterexample.
//!
//! Only `blame` uses this, to check that a goal is false before saying so. Anything outside the subset evaluates to
//! `None`.

use std::collections::BTreeMap;
use std::fmt;

use num_bigint::BigUint;

/// Powers above this are not computed. `2 ^ 256` is the largest that a word contract needs.
const MAX_EXPONENT: u32 = 1024;
/// Nesting beyond this is not read, so generated text cannot exhaust the stack.
const MAX_DEPTH: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Value {
    Nat(BigUint),
    Tuple(Vec<Value>),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Nat(n) => write!(f, "{n}"),
            Value::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(ToString::to_string).collect();
                write!(f, "({})", parts.join(", "))
            }
        }
    }
}

/// The names that are known, such as `x`, `result` or `args.x`.
pub(super) type Values = BTreeMap<String, Value>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Term {
    Nat(BigUint),
    /// A name with its projections, such as `result.0` or `half.result`.
    Name(String),
    Tuple(Vec<Term>),
    Binary(char, Box<Term>, Box<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Prop {
    Compare(Term, char, Term),
    Implies(Box<Prop>, Box<Prop>),
    /// `x < 9; y < 9`, which is how Rattle joins clauses.
    All(Vec<Prop>),
}

impl Term {
    pub(super) fn parse(text: &str) -> Option<Term> {
        let mut p = Parser { tokens: tokens(text)?, at: 0, depth: 0 };
        let term = p.sum()?;
        p.is_done().then_some(term)
    }

    /// The value in AnTT, where `-` stops at zero.
    pub(super) fn value(&self, known: &Values) -> Option<Value> {
        self.eval(known, MAX_DEPTH)
    }

    fn eval(&self, known: &Values, fuel: usize) -> Option<Value> {
        let fuel = fuel.checked_sub(1)?;
        Some(match self {
            Term::Nat(n) => Value::Nat(n.clone()),
            Term::Tuple(parts) => Value::Tuple(parts.iter().map(|t| t.eval(known, fuel)).collect::<Option<_>>()?),
            Term::Name(name) => {
                if let Some(value) = known.get(name) {
                    return Some(value.clone());
                }
                let mut path = name.split('.');
                let mut value = known.get(path.next()?)?;
                for part in path {
                    let Value::Tuple(parts) = value else { return None };
                    value = parts.get(part.parse::<usize>().ok()?)?;
                }
                value.clone()
            }
            Term::Binary(op, lhs, rhs) => {
                let (Value::Nat(a), Value::Nat(b)) = (lhs.eval(known, fuel)?, rhs.eval(known, fuel)?) else {
                    return None;
                };
                let zero = BigUint::ZERO;
                Value::Nat(match op {
                    '+' => a + b,
                    '*' => a * b,
                    '-' if a >= b => a - b,
                    '-' => zero,
                    '/' if b != zero => a / b,
                    '%' if b != zero => a % b,
                    '^' => {
                        let exponent = u32::try_from(&b).ok().filter(|e| *e <= MAX_EXPONENT)?;
                        if a.bits() * u64::from(exponent) > u64::from(MAX_EXPONENT) * 2 {
                            return None;
                        }
                        a.pow(exponent)
                    }
                    _ => return None,
                })
            }
        })
    }
}

impl Prop {
    pub(super) fn parse(text: &str) -> Option<Prop> {
        let mut p = Parser { tokens: tokens(text)?, at: 0, depth: 0 };
        let mut all = vec![p.prop()?];
        while p.symbol(";").is_some() {
            all.push(p.prop()?);
        }
        p.is_done().then(|| if all.len() == 1 { all.remove(0) } else { Prop::All(all) })
    }

    pub(super) fn holds(&self, known: &Values) -> Option<bool> {
        match self {
            Prop::All(props) => {
                let each: Vec<Option<bool>> = props.iter().map(|p| p.holds(known)).collect();
                if each.contains(&Some(false)) {
                    Some(false)
                } else {
                    each.into_iter().collect::<Option<Vec<_>>>().map(|_| true)
                }
            }
            Prop::Implies(when, then) => {
                if when.holds(known)? {
                    then.holds(known)
                } else {
                    Some(true)
                }
            }
            Prop::Compare(lhs, op, rhs) => {
                let (lhs, rhs) = (lhs.value(known)?, rhs.value(known)?);
                match (op, &lhs, &rhs) {
                    ('≡', ..) => Some(lhs == rhs),
                    ('≢', ..) => Some(lhs != rhs),
                    ('<', Value::Nat(a), Value::Nat(b)) => Some(a < b),
                    ('≤', Value::Nat(a), Value::Nat(b)) => Some(a <= b),
                    ('>', Value::Nat(a), Value::Nat(b)) => Some(a > b),
                    ('≥', Value::Nat(a), Value::Nat(b)) => Some(a >= b),
                    _ => None,
                }
            }
        }
    }

    /// The right side of `... → result ≡ t`, where the conditions hold.
    pub(super) fn required_result(&self, known: &Values) -> Option<Value> {
        match self {
            Prop::Implies(when, then) if when.holds(known)? => then.required_result(known),
            Prop::Compare(Term::Name(name), '≡', rhs) if name == "result" => rhs.value(known),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Nat(BigUint),
    Name(String),
    Symbol(char),
}

/// `None` if the text holds a character outside the subset.
fn tokens(text: &str) -> Option<Vec<Token>> {
    let mut out = vec![];
    let mut rest = text.trim_start();
    while let Some(c) = rest.chars().next() {
        let two = [("==", '≡'), ("!=", '≢'), ("<=", '≤'), (">=", '≥'), ("->", '→')];
        let len = if c.is_ascii_digit() {
            let len = rest.find(|c: char| !(c.is_ascii_digit() || c == '_')).unwrap_or(rest.len());
            // A suffix such as `1u8` or `0x10` is not a plain decimal.
            if rest[len..].starts_with(|c: char| c.is_alphanumeric()) {
                return None;
            }
            out.push(Token::Nat(rest[..len].replace('_', "").parse().ok()?));
            len
        } else if c.is_alphabetic() || c == '_' {
            let len = rest.find(|c: char| !(c.is_alphanumeric() || "_-.".contains(c))).unwrap_or(rest.len());
            out.push(Token::Name(rest[..len].to_owned()));
            len
        } else if let Some((spelling, symbol)) = two.iter().find(|(s, _)| rest.starts_with(s)) {
            out.push(Token::Symbol(*symbol));
            spelling.len()
        } else if "+-*/%^(),;<>≤≥≡≢→".contains(c) {
            out.push(Token::Symbol(c));
            c.len_utf8()
        } else {
            return None;
        };
        rest = rest[len..].trim_start();
    }
    Some(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    depth: usize,
}

impl Parser {
    fn is_done(&self) -> bool {
        self.at == self.tokens.len()
    }

    /// Takes the next token if it is one of `symbols`.
    fn symbol(&mut self, symbols: &str) -> Option<char> {
        match self.tokens.get(self.at) {
            Some(Token::Symbol(c)) if symbols.contains(*c) => {
                self.at += 1;
                Some(*c)
            }
            _ => None,
        }
    }

    fn prop(&mut self) -> Option<Prop> {
        let lhs = self.sum()?;
        let op = self.symbol("≡≢<≤>≥")?;
        let compare = Prop::Compare(lhs, op, self.sum()?);
        if self.symbol("→").is_none() {
            return Some(compare);
        }
        self.deeper(|p| Some(Prop::Implies(Box::new(compare), Box::new(p.prop()?))))
    }

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.depth += 1;
        let out = if self.depth > MAX_DEPTH { None } else { f(self) };
        self.depth -= 1;
        out
    }

    fn sum(&mut self) -> Option<Term> {
        self.left("+-", Self::product)
    }

    fn product(&mut self) -> Option<Term> {
        self.left("*/%", Self::power)
    }

    fn left(&mut self, ops: &str, operand: fn(&mut Self) -> Option<Term>) -> Option<Term> {
        let mut lhs = operand(self)?;
        // A chain nests to the left without any nesting in its text.
        for length in 1.. {
            let Some(op) = self.symbol(ops) else { break };
            if length == MAX_DEPTH {
                return None;
            }
            lhs = Term::Binary(op, Box::new(lhs), Box::new(operand(self)?));
        }
        Some(lhs)
    }

    fn power(&mut self) -> Option<Term> {
        let base = self.atom()?;
        match self.symbol("^") {
            Some(op) => self.deeper(|p| Some(Term::Binary(op, Box::new(base), Box::new(p.power()?)))),
            None => Some(base),
        }
    }

    fn atom(&mut self) -> Option<Term> {
        if self.symbol("(").is_some() {
            return self.deeper(|p| {
                let mut parts = vec![p.sum()?];
                while p.symbol(",").is_some() {
                    parts.push(p.sum()?);
                }
                p.symbol(")")?;
                Some(if parts.len() == 1 { parts.remove(0) } else { Term::Tuple(parts) })
            });
        }
        let term = match self.tokens.get(self.at)? {
            Token::Nat(n) => Term::Nat(n.clone()),
            Token::Name(n) => Term::Name(n.clone()),
            Token::Symbol(_) => return None,
        };
        self.at += 1;
        Some(term)
    }
}

/// Splits at the commas outside parentheses.
pub(super) fn split_commas(text: &str) -> Vec<&str> {
    let mut out = vec![];
    let (mut depth, mut start) = (0i32, 0);
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if !text[start..].trim().is_empty() {
        out.push(&text[start..]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn propositions_follow_antt() {
        let nat = |n: u8| Value::Nat(n.into());
        let known =
            Values::from([("x".to_owned(), nat(10)), ("result".to_owned(), Value::Tuple(vec![nat(12), nat(7)]))]);
        for (text, expected) in [
            ("x < 11", Some(true)),
            ("x < 10", Some(false)),
            // Truncated subtraction, right-nested powers, and precedence.
            ("x - 11 ≡ 0", Some(true)),
            ("2 ^ 3 ^ 2 ≡ 512", Some(true)),
            ("2 * 2 ^ 3 + 1 ≡ 17", Some(true)),
            ("x - 3 - 2 ≡ 5", Some(true)),
            ("result.0 ≡ 12", Some(true)),
            ("result.1 ≡ x", Some(false)),
            ("x < 5 → result.0 ≡ 0", Some(true)),
            ("x ≥ 5 → result.0 ≡ 0", Some(false)),
            ("x < 11; x > 2", Some(true)),
            ("x < 11; x < 10; x > 2", Some(false)),
            // Outside the subset, or unknown here.
            ("x / 0 ≡ 0", None),
            ("x < 11 × x > 2", None),
            ("Even x", None),
            ("y < 3", None),
            ("x < 11 ∧ x > 2", None),
            ("2 ^ 5000 > x", None),
        ] {
            assert_eq!(Prop::parse(text).and_then(|p| p.holds(&known)), expected, "{text}");
        }
    }

    /// On a test's 2 MB stack.
    #[test]
    fn a_proposition_too_large_to_read_is_left_alone() {
        let known = Values::from([("x".to_owned(), Value::Nat(0u8.into()))]);
        for (long, short) in [
            (format!("x{} < 9", " + x".repeat(100_000)), format!("x{} < 9", " + x".repeat(20))),
            (format!("{}x{} < 9", "(".repeat(100_000), ")".repeat(100_000)), "(((x))) < 9".to_owned()),
            (format!("{}x < 9", "x < 9 → ".repeat(100_000)), "x < 9 → x < 9 → x < 9".to_owned()),
            (format!("1{} > x", " ^ 1".repeat(100_000)), "1 ^ 1 ^ 1 > x".to_owned()),
        ] {
            assert_eq!(Prop::parse(&long), None);
            assert_eq!(Prop::parse(&short).unwrap().holds(&known), Some(true), "{short}");
        }
    }
}

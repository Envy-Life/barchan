//! The Solidity ABI encoding that cases need to state calldata, return data, revert data and logs.
//!
//! This encoder serves expectations, so it shares nothing with `codegen::abi`'s generated code. Its tests pin it
//! against the worked examples of the ABI specification.

use anyhow::{Context, Result, anyhow, bail, ensure};
use num_bigint::{BigInt, BigUint, Sign};
use serde_json::Value;

use crate::address::Address;
use crate::codegen::abi::keccak256;

/// A Solidity ABI type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    /// `uintN`, with its width in bits.
    Uint(usize),
    /// `intN`, with its width in bits.
    Int(usize),
    Bool,
    Address,
    /// `bytesN`, or `function` as `bytes24`.
    FixedBytes(usize),
    Bytes,
    String,
    /// `T[n]`, or `T[]` without a length.
    Array(Box<Type>, Option<usize>),
    Tuple(Vec<Type>),
}

/// Resolves a name after `@` to an address.
pub type Names<'a> = &'a dyn Fn(&str) -> Result<Address>;

impl Type {
    /// Parses one type, such as `(address,uint256[])[2]`.
    pub fn parse(text: &str) -> Result<Type> {
        if let Some(inner) = text.strip_suffix(']') {
            let open = inner.rfind('[').with_context(|| format!("unbalanced `]` in type `{text}`"))?;
            let element = Box::new(Type::parse(&inner[..open])?);
            let length = match &inner[open + 1..] {
                "" => None,
                n => Some(n.parse().with_context(|| format!("array length in `{text}`"))?),
            };
            return Ok(Type::Array(element, length));
        }
        if let Some(inner) = text.strip_prefix('(') {
            let inner = inner.strip_suffix(')').with_context(|| format!("unbalanced `(` in type `{text}`"))?;
            return Ok(Type::Tuple(split(inner)?.into_iter().map(Type::parse).collect::<Result<_>>()?));
        }
        let width = |digits: &str, unit: usize, max: usize| -> Result<usize> {
            let n: usize = digits.parse().with_context(|| format!("unknown type `{text}`"))?;
            ensure!(n > 0 && n <= max && n.is_multiple_of(unit), "no type `{text}`");
            Ok(n)
        };
        Ok(match text {
            "bool" => Type::Bool,
            "address" | "address payable" => Type::Address,
            "bytes" => Type::Bytes,
            "string" => Type::String,
            "function" => Type::FixedBytes(24),
            _ => {
                if let Some(n) = text.strip_prefix("uint") {
                    Type::Uint(width(n, 8, 256)?)
                } else if let Some(n) = text.strip_prefix("int") {
                    Type::Int(width(n, 8, 256)?)
                } else if let Some(n) = text.strip_prefix("bytes") {
                    Type::FixedBytes(width(n, 1, 32)?)
                } else {
                    bail!("unknown type `{text}`; write the canonical ABI name, such as `uint256`")
                }
            }
        })
    }

    fn is_dynamic(&self) -> bool {
        match self {
            Type::Bytes | Type::String | Type::Array(_, None) => true,
            Type::Array(t, Some(_)) => t.is_dynamic(),
            Type::Tuple(ts) => ts.iter().any(Type::is_dynamic),
            _ => false,
        }
    }

    /// Encodes `value` alone, without the offset that a dynamic value needs inside a sequence.
    pub fn encode(&self, value: &Value, names: Names) -> Result<Vec<u8>> {
        let fail = || format!("cannot encode {value} as {self:?}");
        Ok(match self {
            Type::Uint(bits) => {
                let v = unsigned(value).with_context(fail)?;
                ensure!(v.bits() as usize <= *bits, "{value} does not fit uint{bits}");
                left_pad(&v.to_bytes_be())
            }
            Type::Int(bits) => signed(value, *bits).with_context(fail)?,
            Type::Bool => {
                let v = value.as_bool().or_else(|| match value.as_str() {
                    Some("true") => Some(true),
                    Some("false") => Some(false),
                    _ => None,
                });
                left_pad(&[u8::from(v.with_context(fail)?)])
            }
            Type::Address => address(value, names).with_context(fail)?.word().to_vec(),
            Type::FixedBytes(n) => {
                let mut b = bytes(value).with_context(fail)?;
                ensure!(b.len() == *n, "{value} is {} bytes, not bytes{n}", b.len());
                b.resize(32, 0);
                b
            }
            Type::Bytes => tail(&bytes(value).with_context(fail)?),
            Type::String => tail(value.as_str().with_context(fail)?.as_bytes()),
            Type::Array(t, length) => {
                let items = value.as_array().with_context(fail)?;
                if let Some(n) = length {
                    ensure!(items.len() == *n, "{value} has {} elements, not {n}", items.len());
                }
                let body = sequence(&vec![(**t).clone(); items.len()], items, names)?;
                match length {
                    Some(_) => body,
                    None => [left_pad(&items.len().to_be_bytes()), body].concat(),
                }
            }
            Type::Tuple(ts) => sequence(ts, value.as_array().with_context(fail)?, names)?,
        })
    }

    /// An indexed event argument: the value's word, or for a dynamic or compound value the hash of its in-place
    /// encoding, without lengths or offsets.
    fn topic(&self, value: &Value, names: Names) -> Result<[u8; 32]> {
        Ok(match self {
            Type::Bytes => keccak256(&bytes(value)?),
            Type::String => keccak256(text(value)?.as_bytes()),
            Type::Array(..) | Type::Tuple(_) => keccak256(&self.in_place(value, names)?),
            _ => self.encode(value, names)?.try_into().expect("a static scalar encodes as one word"),
        })
    }

    fn in_place(&self, value: &Value, names: Names) -> Result<Vec<u8>> {
        let parts = |ts: &[&Type]| -> Result<Vec<u8>> {
            let items = value.as_array().context("expected an array")?;
            ensure!(items.len() == ts.len(), "{value} has {} elements, not {}", items.len(), ts.len());
            ts.iter().zip(items).map(|(t, v)| t.in_place(v, names)).collect::<Result<Vec<_>>>().map(|v| v.concat())
        };
        match self {
            Type::Bytes => Ok(right_pad(bytes(value)?)),
            Type::String => Ok(right_pad(text(value)?.as_bytes().to_vec())),
            Type::Array(t, length) => {
                parts(&vec![&**t; length.unwrap_or_else(|| value.as_array().map_or(0, Vec::len))])
            }
            Type::Tuple(ts) => parts(&ts.iter().collect::<Vec<_>>()),
            _ => self.encode(value, names),
        }
    }
}

/// Splits `a,(b,c),d` at its top-level commas.
fn split(text: &str) -> Result<Vec<&str>> {
    if text.is_empty() {
        return Ok(vec![]);
    }
    let (mut out, mut depth, mut start) = (vec![], 0usize, 0);
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1).with_context(|| format!("unbalanced `)` in `{text}`"))?,
            ',' if depth == 0 => {
                out.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    ensure!(depth == 0, "unbalanced `(` in `{text}`");
    out.push(text[start..].trim());
    Ok(out)
}

/// Encodes `values` as the ABI encodes a tuple of `types`: heads, then the tails of dynamic values.
fn sequence(types: &[Type], values: &[Value], names: Names) -> Result<Vec<u8>> {
    ensure!(types.len() == values.len(), "{} values for {} types", values.len(), types.len());
    let parts = types.iter().zip(values).map(|(t, v)| t.encode(v, names)).collect::<Result<Vec<_>>>()?;
    let head: usize = types.iter().zip(&parts).map(|(t, p)| if t.is_dynamic() { 32 } else { p.len() }).sum();
    let (mut heads, mut tails) = (vec![], vec![]);
    for (t, p) in types.iter().zip(parts) {
        if t.is_dynamic() {
            heads.extend(left_pad(&(head + tails.len()).to_be_bytes()));
            tails.extend(p);
        } else {
            heads.extend(p);
        }
    }
    heads.extend(tails);
    Ok(heads)
}

/// Encodes `values` under the tuple `types`, such as `(address,uint256)`.
pub fn tuple(types: &str, values: &[Value], names: Names) -> Result<Vec<u8>> {
    let Type::Tuple(ts) = Type::parse(types)? else { bail!("`{types}` is not a parenthesized type list") };
    sequence(&ts, values, names).with_context(|| format!("arguments of `{types}`"))
}

/// The selector of `signature` followed by its encoded arguments.
pub fn call(signature: &str, args: &[Value], names: Names) -> Result<Vec<u8>> {
    let open = signature.find('(').with_context(|| format!("`{signature}` has no parameter list"))?;
    ensure!(open > 0 && !signature.contains(' '), "`{signature}` is not a canonical signature");
    let selector = &keccak256(signature.as_bytes())[..4];
    Ok([selector, &tuple(&signature[open..], args, names)?].concat())
}

/// The topics and data of a log of `event`, such as `Transfer(address indexed,address indexed,uint256)`.
pub fn log(event: &str, args: &[Value], names: Names) -> Result<(Vec<[u8; 32]>, Vec<u8>)> {
    let open = event.find('(').with_context(|| format!("`{event}` has no field list"))?;
    let inner = event[open + 1..].strip_suffix(')').with_context(|| format!("`{event}` has no closing `)`"))?;
    let fields = split(inner)?;
    ensure!(fields.len() == args.len(), "`{event}` has {} fields and {} arguments", fields.len(), args.len());
    let fields: Vec<(&str, bool)> =
        fields.into_iter().map(|f| f.strip_suffix(" indexed").map_or((f, false), |t| (t.trim(), true))).collect();
    let canonical = format!("{}({})", &event[..open], fields.iter().map(|(t, _)| *t).collect::<Vec<_>>().join(","));
    let mut topics = vec![keccak256(canonical.as_bytes())];
    let (mut types, mut values) = (vec![], vec![]);
    for ((name, indexed), value) in fields.iter().zip(args) {
        let ty = Type::parse(name)?;
        if *indexed {
            topics.push(ty.topic(value, names)?);
        } else {
            types.push(ty);
            values.push(value.clone());
        }
    }
    Ok((topics, sequence(&types, &values, names)?))
}

/// Reads an address: `@name`, or `0x` and 40 hex digits of any case.
pub fn address(value: &Value, names: Names) -> Result<Address> {
    let text = value.as_str().with_context(|| format!("expected an address, found {value}"))?;
    match text.strip_prefix('@') {
        Some(name) => names(name),
        None => Address::parse(&text.to_ascii_lowercase()),
    }
}

/// Reads `0x`-prefixed hex.
pub fn hex_bytes(text: &str) -> Result<Vec<u8>> {
    let digits = text.strip_prefix("0x").with_context(|| format!("expected `0x` and hex digits, found `{text}`"))?;
    hex::decode(digits).with_context(|| format!("`{text}` is not hex"))
}

fn bytes(value: &Value) -> Result<Vec<u8>> {
    hex_bytes(value.as_str().with_context(|| format!("expected hex bytes, found {value}"))?)
}

fn text(value: &Value) -> Result<&str> {
    value.as_str().context("expected a string")
}

fn number(value: &Value) -> Result<String> {
    match value {
        Value::String(s) => Ok(s.clone()),
        Value::Number(n) if n.is_i64() || n.is_u64() => Ok(n.to_string()),
        _ => Err(anyhow!("expected an integer, found {value}")),
    }
}

fn unsigned(value: &Value) -> Result<BigUint> {
    let text = number(value)?;
    let parsed = match text.strip_prefix("0x") {
        Some(hex) => BigUint::parse_bytes(hex.as_bytes(), 16),
        None => BigUint::parse_bytes(text.as_bytes(), 10),
    };
    parsed.with_context(|| format!("`{text}` is not an unsigned integer"))
}

fn signed(value: &Value, bits: usize) -> Result<Vec<u8>> {
    let text = number(value)?;
    let v: BigInt = text.parse().map_err(|_| anyhow!("`{text}` is not an integer"))?;
    let half = BigInt::from(1) << (bits - 1);
    ensure!(v < half && v >= -half, "{text} does not fit int{bits}");
    let v = if v.sign() == Sign::Minus { v + (BigInt::from(1) << 256usize) } else { v };
    Ok(left_pad(&v.to_bytes_be().1))
}

fn left_pad(b: &[u8]) -> Vec<u8> {
    let mut w = vec![0; 32 - b.len()];
    w.extend(b);
    w
}

fn right_pad(mut b: Vec<u8>) -> Vec<u8> {
    b.resize(b.len().next_multiple_of(32), 0);
    b
}

/// The length word and padded content of a `bytes` or `string` value.
fn tail(b: &[u8]) -> Vec<u8> {
    [left_pad(&b.len().to_be_bytes()), right_pad(b.to_vec())].concat()
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn no_names(name: &str) -> Result<Address> {
        bail!("no name {name}")
    }

    fn args(v: Value) -> Vec<Value> {
        v.as_array().unwrap().clone()
    }

    #[test]
    fn matches_the_worked_examples_of_the_abi_specification() {
        // https://docs.soliditylang.org/en/v0.8.30/abi-spec.html#examples and #use-of-dynamic-types
        for (signature, values, want) in [
            ("baz(uint32,bool)", json!(["69", true]), "cdcd77c0 45 1"),
            ("bar(bytes3[2])", json!([["0x616263", "0x646566"]]), "fce353f6 <616263 <646566"),
            (
                "sam(bytes,bool,uint256[])",
                json!(["0x64617665", true, ["1", "2", "3"]]),
                "a5643bf2 60 1 a0 4 <64617665 3 1 2 3",
            ),
            (
                "f(uint256,uint32[],bytes10,bytes)",
                json!(["0x123", ["0x456", "0x789"], "0x31323334353637383930", "0x48656c6c6f2c20776f726c6421"]),
                "8be65246 123 80 <31323334353637383930 e0 2 456 789 d <48656c6c6f2c20776f726c6421",
            ),
            (
                "g(uint256[][],string[])",
                json!([[["1", "2"], ["3"]], ["one", "two", "three"]]),
                "2289b18c 40 140 2 40 a0 2 1 2 1 3 3 60 a0 e0 3 <6f6e65 3 <74776f 5 <7468726565",
            ),
        ] {
            let mut words = want.split(' ');
            let mut expected = words.next().unwrap().to_owned();
            for w in words {
                expected += &w.strip_prefix('<').map_or_else(|| format!("{w:0>64}"), |l| format!("{l:0<64}"));
            }
            assert_eq!(hex::encode(call(signature, &args(values), &no_names).unwrap()), expected, "{signature}");
        }
    }

    #[test]
    fn signed_values_and_events_follow_the_specification() {
        assert_eq!(tuple("(int8)", &args(json!(["-1"])), &no_names).unwrap(), [0xff; 32]);
        assert!(tuple("(int8)", &args(json!(["128"])), &no_names).is_err());
        assert!(tuple("(uint8)", &args(json!(["256"])), &no_names).is_err());
        let a = "0x1111111111111111111111111111111111111111";
        let (topics, data) =
            log("Transfer(address indexed,address indexed,uint256)", &args(json!([a, a, "7"])), &no_names).unwrap();
        assert_eq!(hex::encode(topics[0]), "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef");
        assert_eq!((topics.len(), data[31]), (3, 7));
        let (topics, _) = log("S(string indexed)", &args(json!(["abc"])), &no_names).unwrap();
        assert_eq!(topics[1], keccak256(b"abc"));
        // The hash of the elements says nothing about their number, so only the type can.
        for (event, values, fits) in [
            ("F(uint256[2] indexed)", json!([["1", "2"]]), true),
            ("F(uint256[2] indexed)", json!([["1"]]), false),
            ("F(uint256[2] indexed)", json!([["1", "2", "3"]]), false),
            ("F(uint256[2][] indexed)", json!([[["1", "2"], ["3"]]]), false),
            ("F(uint256[] indexed)", json!([["1", "2", "3"]]), true),
        ] {
            assert_eq!(log(event, &args(values.clone()), &no_names).is_ok(), fits, "{event} {values}");
        }
    }

    #[test]
    fn malformed_types_and_values_are_named() {
        for (text, needle) in
            [("uint", "unknown type"), ("uint7", "no type"), ("(uint8", "unbalanced"), ("bytes33", "no type")]
        {
            let err = format!("{:#}", Type::parse(text).unwrap_err());
            assert!(err.contains(needle), "{text}: {err}");
        }
        assert!(call("f (uint256)", &[], &no_names).is_err());
        assert!(tuple("(bytes2)", &args(json!(["0x61"])), &no_names).is_err());
    }
}

//! JSON-RPC 2.0 messages framed by `Content-Length` headers, as the Language Server Protocol sends them.

use std::io::{BufRead, Read, Write};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

/// The JSON-RPC and LSP error codes this server sends.
pub const PARSE_ERROR: i64 = -32700;
pub const INVALID_REQUEST: i64 = -32600;
pub const METHOD_NOT_FOUND: i64 = -32601;
pub const INVALID_PARAMS: i64 = -32602;
pub const NOT_INITIALIZED: i64 = -32002;
/// The request was valid, but the server could not carry it out, such as formatting text that does not parse.
pub const REQUEST_FAILED: i64 = -32803;

/// A longer body is refused, so that a corrupt header cannot exhaust memory.
const MAX_BODY: usize = 64 << 20;

/// What one frame held.
#[derive(Debug, PartialEq)]
pub enum Frame {
    Message(Value),
    /// A complete frame that is not JSON. The next frame can still be read.
    Malformed(String),
    End,
}

/// Reads one frame. Fails if the stream breaks or a header leaves no way to find the next frame.
pub fn read(input: &mut impl BufRead) -> Result<Frame> {
    let mut length = None;
    let mut started = false;
    loop {
        let mut line = String::new();
        if input.by_ref().take(8192).read_line(&mut line).context("could not read a message header")? == 0 {
            if started {
                bail!("the input ended inside a message header");
            }
            return Ok(Frame::End);
        }
        started = true;
        let line = line.trim_end_matches(['\r', '\n']);
        if line.is_empty() {
            break;
        }
        let (name, value) = line.split_once(':').with_context(|| format!("not a message header: {line:?}"))?;
        if name.eq_ignore_ascii_case("content-length") {
            length = Some(value.trim().parse::<usize>().with_context(|| format!("not a length: {line:?}"))?);
        }
    }
    let length = length.context("a message has no Content-Length header")?;
    if length > MAX_BODY {
        bail!("a message of {length} bytes is over the limit of {MAX_BODY}");
    }
    let mut body = vec![0; length];
    input.read_exact(&mut body).context("the input ended inside a message")?;
    Ok(match serde_json::from_slice(&body) {
        Ok(message) => Frame::Message(message),
        Err(e) => Frame::Malformed(e.to_string()),
    })
}

/// Writes one frame.
pub fn write(output: &mut impl Write, message: &Value) -> Result<()> {
    let body = message.to_string();
    write!(output, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    output.flush().context("could not write to the editor")
}

pub fn response(id: &Value, result: Value) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "result": result })
}

pub fn error(id: &Value, code: i64, message: &str) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } })
}

pub fn notification(method: &str, params: Value) -> Value {
    json!({ "jsonrpc": "2.0", "method": method, "params": params })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_survive_a_malformed_body_but_not_a_malformed_header() {
        let mut out = vec![];
        write(&mut out, &json!({ "text": "≡" })).unwrap();
        out.extend(b"content-length: 3\r\nContent-Type: x\r\n\r\n{,}");
        write(&mut out, &json!(1)).unwrap();
        let mut input = out.as_slice();
        assert_eq!(read(&mut input).unwrap(), Frame::Message(json!({ "text": "≡" })));
        assert!(matches!(read(&mut input).unwrap(), Frame::Malformed(_)));
        assert_eq!(read(&mut input).unwrap(), Frame::Message(json!(1)));
        assert_eq!(read(&mut input).unwrap(), Frame::End);
        for bad in
            ["Content-Length: x\r\n\r\n", "\r\n", "Content-Length: 9\r\n\r\n{}", "hello\r\n", "Content-Length: 1"]
        {
            assert!(read(&mut bad.as_bytes()).is_err(), "{bad:?}");
        }
        assert!(read(&mut format!("Content-Length: {}\r\n\r\n", MAX_BODY + 1).as_bytes()).is_err());
    }
}

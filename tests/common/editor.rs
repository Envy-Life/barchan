//! A scripted editor that drives the real `barchan lsp` over its standard input and output (RFC 0031).
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

pub const BIN: &str = env!("CARGO_BIN_EXE_barchan");
pub const PATIENCE: Duration = Duration::from_secs(20);
/// For the real toolchain, whose first check waits for Bazel, on a machine that may be busy.
pub const TOOLCHAIN_PATIENCE: Duration = Duration::from_secs(180);

/// An editor with one server. It keeps the last diagnostics that the server published for each file.
pub struct Editor {
    pub server: Child,
    pub input: ChildStdin,
    pub messages: Receiver<Value>,
    pub root: PathBuf,
    pub shown: BTreeMap<String, Value>,
    /// Every `publishDiagnostics`, in order.
    pub published: Vec<Value>,
    /// Where to write each message of the session, one per line, after `->` for the server and `<-` for the editor.
    pub record: Option<std::fs::File>,
    pub logs: Vec<String>,
    pub next_id: u64,
    pub versions: BTreeMap<String, i64>,
    pub patience: Duration,
}

impl Editor {
    pub fn start(root: &Path) -> Self {
        Self::start_with(root, &[])
    }

    pub fn start_with(root: &Path, options: &[&str]) -> Self {
        let mut server = Command::new(BIN)
            .arg("lsp")
            .args(options)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("the server starts");
        let mut output = BufReader::new(server.stdout.take().unwrap());
        let (send, messages) = mpsc::channel();
        std::thread::spawn(move || {
            while let Some(message) = read_message(&mut output) {
                if send.send(message).is_err() {
                    return;
                }
            }
        });
        let input = server.stdin.take().unwrap();
        let root = root.canonicalize().unwrap();
        let (shown, logs, versions) = (BTreeMap::new(), vec![], BTreeMap::new());
        let mut editor = Editor {
            server,
            input,
            messages,
            root,
            shown,
            published: vec![],
            record: None,
            logs,
            next_id: 0,
            versions,
            patience: PATIENCE,
        };
        let reply = editor.request("initialize", json!({ "capabilities": {} }));
        assert_eq!(reply["result"]["capabilities"]["positionEncoding"], "utf-16");
        editor.notify("initialized", json!({}));
        editor
    }

    /// Records a message without the paths of this machine.
    fn note(&mut self, arrow: &str, body: &str) {
        let root = self.root.display().to_string();
        if let Some(record) = &mut self.record {
            writeln!(record, "{arrow} {}", body.replace(&root, "/project")).unwrap();
        }
    }

    pub fn write(&mut self, body: &str) {
        self.note("->", body);
        write!(self.input, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
        self.input.flush().unwrap();
    }

    pub fn notify(&mut self, method: &str, params: Value) {
        self.write(&json!({ "jsonrpc": "2.0", "method": method, "params": params }).to_string());
    }

    /// Takes the next message, noting diagnostics and logs.
    pub fn receive(&mut self, deadline: Instant) -> Value {
        let wait = deadline.saturating_duration_since(Instant::now());
        let message = self.messages.recv_timeout(wait).unwrap_or_else(|e| {
            panic!("{e}; shown: {:#?}; logs: {:#?}", self.shown, self.logs);
        });
        self.note("<-", &message.to_string());
        match message["method"].as_str() {
            Some("textDocument/publishDiagnostics") => {
                let uri = message["params"]["uri"].as_str().unwrap().to_owned();
                self.shown.insert(uri, message["params"].clone());
                self.published.push(message["params"].clone());
            }
            Some("window/logMessage") => self.logs.push(message["params"]["message"].as_str().unwrap().to_owned()),
            _ => {}
        }
        message
    }

    pub fn request(&mut self, method: &str, params: Value) -> Value {
        self.next_id += 1;
        let id = self.next_id;
        self.write(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }).to_string());
        self.reply(&json!(id))
    }

    pub fn reply(&mut self, id: &Value) -> Value {
        let deadline = Instant::now() + self.patience;
        loop {
            let message = self.receive(deadline);
            if message.get("id") == Some(id) && message.get("method").is_none() {
                return message;
            }
        }
    }

    pub fn uri(&self, file: &str) -> String {
        format!("file://{}", self.root.join(file).display())
    }

    pub fn open(&mut self, file: &str) -> String {
        let text = std::fs::read_to_string(self.root.join(file)).unwrap();
        self.open_text(file, &text);
        text
    }

    pub fn open_text(&mut self, file: &str, text: &str) {
        let uri = self.uri(file);
        self.versions.insert(file.to_owned(), 1);
        let document = json!({ "uri": uri, "languageId": "rattle", "version": 1, "text": text });
        self.notify("textDocument/didOpen", json!({ "textDocument": document }));
    }

    /// Replaces the open file's whole text without saving it, and returns the new version.
    pub fn change(&mut self, file: &str, text: &str) -> i64 {
        let version = self.versions.get_mut(file).unwrap();
        *version += 1;
        let version = *version;
        let document = json!({ "uri": self.uri(file), "version": version });
        self.notify(
            "textDocument/didChange",
            json!({ "textDocument": document, "contentChanges": [{ "text": text }] }),
        );
        version
    }

    pub fn at(&mut self, method: &str, file: &str, position: Value) -> Value {
        let params = json!({ "textDocument": { "uri": self.uri(file) }, "position": position, "context": {} });
        self.request(method, params)["result"].clone()
    }

    /// Waits until the server shows, for exactly this version of the file, diagnostics that `accept`.
    pub fn wait_for(&mut self, file: &str, version: i64, accept: impl Fn(&[Value]) -> bool) -> Vec<Value> {
        let deadline = Instant::now() + self.patience;
        let uri = self.uri(file);
        loop {
            if let Some(shown) = self.shown.get(&uri)
                && shown["version"] == version
                && accept(shown["diagnostics"].as_array().unwrap())
            {
                return shown["diagnostics"].as_array().unwrap().clone();
            }
            self.receive(deadline);
        }
    }

    /// The errors that Rattle or the configuration caused, without notes about the build.
    pub fn errors(&mut self, file: &str, version: i64, count: usize) -> Vec<Value> {
        let is_error = |d: &&Value| d["severity"] == 1;
        let shown = self.wait_for(file, version, |all| all.iter().filter(is_error).count() == count);
        shown.iter().filter(is_error).cloned().collect()
    }

    pub fn wait_for_log(&mut self, needle: &str) {
        let deadline = Instant::now() + self.patience;
        while !self.logs.iter().any(|l| l.contains(needle)) {
            self.receive(deadline);
        }
    }

    pub fn finish(mut self) {
        assert_eq!(self.request("shutdown", Value::Null)["result"], Value::Null);
        self.notify("exit", Value::Null);
        assert!(self.server.wait().unwrap().success());
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.server.kill();
        let _ = self.server.wait();
    }
}

fn read_message(output: &mut impl BufRead) -> Option<Value> {
    let mut length = 0;
    loop {
        let mut line = String::new();
        if output.read_line(&mut line).ok()? == 0 {
            return None;
        }
        match line.trim_end() {
            "" => break,
            header => length = header.strip_prefix("Content-Length: ")?.parse().ok()?,
        }
    }
    let mut body = vec![0; length];
    output.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

/// The LSP position `into` bytes after the only occurrence of `needle`, by counting UTF-16 units here.
pub fn position(text: &str, needle: &str, into: usize) -> Value {
    assert_eq!(text.matches(needle).count(), 1, "`{needle}` must occur once");
    let before = &text[..text.find(needle).unwrap() + into];
    let line = before.matches('\n').count();
    let column = before.rsplit('\n').next().unwrap().encode_utf16().count();
    json!({ "line": line, "character": column })
}

/// The range of `needle`'s first `len` bytes.
pub fn span(text: &str, needle: &str, len: usize) -> Value {
    json!({ "start": position(text, needle, 0), "end": position(text, needle, len) })
}

pub fn labels(items: &Value) -> Vec<&str> {
    items.as_array().unwrap().iter().map(|i| i["label"].as_str().unwrap()).collect()
}

/// Fails with what to do when a test of `full_toolchain` runs without Rattle.
pub fn need_rattle() {
    let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("vendor/rattle/rattle/build/rattle").is_file();
    assert!(
        built && std::env::var_os("BARCHAN_BAZEL").is_some(),
        "missing Rattle; run `scripts/setup-toolchain.sh --rattle` and set its `--env`, or pass `--skip full_toolchain::`"
    );
}

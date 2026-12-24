// A client for `barchan lsp`. It has no dependencies, so it runs from this directory without an install.
'use strict';

const vscode = require('vscode');
const { spawn } = require('node:child_process');

const LANGUAGES = ['rattle', 'barchan', 'barchan-contract'];
const SELECTOR = LANGUAGES.map((language) => ({ language, scheme: 'file' }));

/** One `barchan lsp` process: JSON-RPC messages, each after its length in bytes. */
class Server {
  constructor(command, args, { onNotification, onExit }) {
    this.pending = new Map();
    this.nextId = 0;
    this.input = Buffer.alloc(0);
    this.onNotification = onNotification;
    this.process = spawn(command, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    this.process.stdout.on('data', (data) => this.read(data));
    let ended = false;
    const end = (why) => {
      if (ended) return;
      ended = true;
      for (const { reject } of this.pending.values()) reject(new Error(why));
      this.pending.clear();
      onExit(why);
    };
    this.process.on('error', (error) => end(error.message));
    this.process.on('exit', (code, signal) => end(`it ended with ${signal ?? `status ${code}`}`));
    // A write after the end has its cause reported by `exit`.
    this.process.stdin.on('error', () => {});
  }

  send(message) {
    const body = Buffer.from(JSON.stringify({ jsonrpc: '2.0', ...message }));
    this.process.stdin.write(`Content-Length: ${body.length}\r\n\r\n`);
    this.process.stdin.write(body);
  }

  notify(method, params) {
    this.send({ method, params });
  }

  request(method, params) {
    const id = ++this.nextId;
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.send({ id, method, params });
    });
  }

  read(data) {
    this.input = Buffer.concat([this.input, data]);
    for (;;) {
      const end = this.input.indexOf('\r\n\r\n');
      if (end < 0) return;
      const length = Number(/Content-Length: (\d+)/i.exec(this.input.toString('ascii', 0, end))[1]);
      const start = end + 4;
      if (this.input.length < start + length) return;
      const message = JSON.parse(this.input.toString('utf8', start, start + length));
      this.input = this.input.subarray(start + length);
      const waiting = this.pending.get(message.id);
      if (message.method) this.onNotification(message.method, message.params);
      else if (waiting) {
        this.pending.delete(message.id);
        if (message.error) waiting.reject(new Error(message.error.message));
        else waiting.resolve(message.result);
      }
    }
  }
}

const position = (p) => ({ line: p.line, character: p.character });
const range = (r) => new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character);
const location = (l) => new vscode.Location(vscode.Uri.parse(l.uri), range(l.range));
const markdown = (content) => new vscode.MarkdownString(content.value);
const named = (document) => ({ textDocument: { uri: document.uri.toString() } });
const at = (document, where) => ({ ...named(document), position: position(where) });

function diagnostic(d) {
  // The protocol counts severities from 1, and the editor from 0.
  const out = new vscode.Diagnostic(range(d.range), d.message, d.severity - 1);
  out.source = d.source;
  out.relatedInformation = d.relatedInformation.map(
    (r) => new vscode.DiagnosticRelatedInformation(location(r.location), r.message),
  );
  return out;
}

function symbol(s) {
  const out = new vscode.DocumentSymbol(s.name, '', s.kind - 1, range(s.range), range(s.selectionRange));
  out.children = s.children.map(symbol);
  return out;
}

function completion(item) {
  const out = new vscode.CompletionItem(item.label, item.kind - 1);
  out.detail = item.detail;
  if (item.documentation) out.documentation = markdown(item.documentation);
  return out;
}

class Client {
  constructor() {
    this.log = vscode.window.createOutputChannel('Barchan');
    this.diagnostics = vscode.languages.createDiagnosticCollection('barchan');
    this.server = null;
    // Whether the server knows the open documents.
    this.ready = false;
  }

  async start() {
    const settings = vscode.workspace.getConfiguration('barchan');
    const command = settings.get('path');
    const server = new Server(command, ['lsp', ...settings.get('arguments')], {
      onNotification: (method, params) => this.notified(method, params),
      onExit: (why) => {
        // A server that was stopped on purpose is no longer this one.
        if (this.server !== server) return;
        this.server = null;
        this.ready = false;
        this.diagnostics.clear();
        vscode.window.showErrorMessage(`Barchan's language server stopped (${command}): ${why}`);
      },
    });
    this.server = server;
    server.process.stderr.on('data', (data) => this.log.append(data.toString()));
    await server.request('initialize', { processId: process.pid, rootUri: null, capabilities: {} });
    server.notify('initialized', {});
    this.ready = true;
    vscode.workspace.textDocuments.forEach((document) => this.opened(document));
  }

  async stop() {
    const server = this.server;
    this.server = null;
    this.ready = false;
    this.diagnostics.clear();
    if (!server) return;
    await server.request('shutdown', null).catch(() => {});
    server.notify('exit', null);
  }

  handles(document) {
    return this.ready && document.uri.scheme === 'file' && LANGUAGES.includes(document.languageId);
  }

  opened(document) {
    if (!this.handles(document)) return;
    const { languageId, version } = document;
    const item = { uri: document.uri.toString(), languageId, version, text: document.getText() };
    this.server.notify('textDocument/didOpen', { textDocument: item });
  }

  changed({ document, contentChanges }) {
    if (!this.handles(document) || contentChanges.length === 0) return;
    const { uri } = named(document).textDocument;
    this.server.notify('textDocument/didChange', {
      textDocument: { uri, version: document.version },
      contentChanges: contentChanges.map((change) => ({
        range: { start: position(change.range.start), end: position(change.range.end) },
        text: change.text,
      })),
    });
  }

  tell(method, document) {
    if (this.handles(document)) this.server.notify(method, named(document));
  }

  notified(method, params) {
    if (method === 'window/logMessage') this.log.appendLine(params.message);
    if (method !== 'textDocument/publishDiagnostics') return;
    const uri = vscode.Uri.parse(params.uri);
    const document = vscode.workspace.textDocuments.find((d) => d.uri.toString() === uri.toString());
    // The text may have changed since the server sent this. It will send more for the newer text.
    if (document && params.version !== undefined && params.version !== document.version) return;
    this.diagnostics.set(uri, params.diagnostics.map(diagnostic));
  }

  /** The answer to a question, or `null` when there is none. */
  async ask(method, params) {
    if (!this.ready) return null;
    return this.server.request(method, params).catch((error) => {
      this.log.appendLine(`${method}: ${error.message}`);
      return null;
    });
  }
}

let client = null;

function activate(context) {
  client = new Client();
  const current = client;
  const { languages, workspace, commands } = vscode;
  const listed = (make) => (found) => (found ?? []).map(make);
  context.subscriptions.push(
    current.log,
    current.diagnostics,
    workspace.onDidOpenTextDocument((document) => current.opened(document)),
    workspace.onDidChangeTextDocument((event) => current.changed(event)),
    workspace.onDidSaveTextDocument((document) => current.tell('textDocument/didSave', document)),
    workspace.onDidCloseTextDocument((document) => current.tell('textDocument/didClose', document)),
    commands.registerCommand('barchan.restart', async () => {
      await current.stop();
      await current.start();
    }),
    languages.registerDefinitionProvider(SELECTOR, {
      provideDefinition: async (document, where) => {
        const found = await current.ask('textDocument/definition', at(document, where));
        return found && location(found);
      },
    }),
    languages.registerReferenceProvider(SELECTOR, {
      provideReferences: (document, where) =>
        current.ask('textDocument/references', at(document, where)).then(listed(location)),
    }),
    languages.registerHoverProvider(SELECTOR, {
      provideHover: async (document, where) => {
        const found = await current.ask('textDocument/hover', at(document, where));
        return found && new vscode.Hover(markdown(found.contents), range(found.range));
      },
    }),
    languages.registerCompletionItemProvider(
      SELECTOR,
      {
        provideCompletionItems: (document, where) =>
          current.ask('textDocument/completion', at(document, where)).then(listed(completion)),
      },
      '.',
      ':',
    ),
    languages.registerDocumentSymbolProvider(SELECTOR, {
      provideDocumentSymbols: (document) =>
        current.ask('textDocument/documentSymbol', named(document)).then(listed(symbol)),
    }),
    languages.registerDocumentFormattingEditProvider(SELECTOR, {
      provideDocumentFormattingEdits: (document) =>
        current
          .ask('textDocument/formatting', { ...named(document), options: {} })
          .then(listed((edit) => new vscode.TextEdit(range(edit.range), edit.newText))),
    }),
  );
  return current.start().catch(() => {});
}

function deactivate() {
  return client?.stop();
}

module.exports = { activate, deactivate };

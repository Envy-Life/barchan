// Runs the extension against the real `barchan lsp`, with a stand-in for the parts of VS Code that it uses:
//   node editors/vscode/test.js target/debug/barchan
// This checks the manifest, the grammars and the client. It does not show that VS Code itself loads them.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const Module = require('node:module');
const os = require('node:os');
const path = require('node:path');

const here = __dirname;
const json = (file) => JSON.parse(fs.readFileSync(path.join(here, file), 'utf8'));
const barchan = path.resolve(process.argv[2] ?? 'target/debug/barchan');

// The manifest names files that exist, and each language has a grammar and a comment style.
const { contributes, main, activationEvents } = json('package.json');
assert.ok(fs.existsSync(path.join(here, main)));
assert.deepEqual(activationEvents, [], 'VS Code derives them from the languages and commands');
for (const language of contributes.languages) {
  assert.ok(json(language.configuration).comments.lineComment, language.id);
  const grammar = contributes.grammars.find((g) => g.language === language.id);
  assert.equal(json(grammar.path).scopeName, grammar.scopeName);
}

/** The scope that a grammar's first matching rule gives each match in a line. A simpler reader than TextMate's. */
function scopes(grammar, line) {
  const out = new Map();
  for (let from = 0; from < line.length; ) {
    let best = null;
    for (const rule of grammar.patterns) {
      const regex = new RegExp(rule.match ?? rule.begin, 'g');
      regex.lastIndex = from;
      const found = regex.exec(line);
      if (found && (!best || found.index < best.found.index)) best = { found, rule };
    }
    if (!best) break;
    const { found, rule } = best;
    let end = found.index + found[0].length;
    if (rule.end) {
      const close = new RegExp(rule.end, 'g');
      close.lastIndex = end;
      end = (close.exec(line)?.index ?? line.length) + 1;
    }
    const captured = Object.entries(rule.captures ?? {}).map(([i, { name }]) => [found[i], name]);
    const all = captured.length > 0 ? captured : [[line.slice(found.index, end), rule.name]];
    all.forEach(([text, name]) => out.set(text, name));
    from = Math.max(end, from + 1);
  }
  return out;
}

for (const [language, line, expected] of [
  ['rattle', 'pub fn add(a: u16) -> u16 // sum', { add: 'entity.name.function', u16: 'storage.type', '// sum': 'comment' }],
  ['rattle', '    requires { a <= 0x10 }', { requires: 'keyword.other.proof', '0x10': 'constant.numeric' }],
  ['barchan', 'library Fees { fn share(a: uint256) pure {', { Fees: 'entity.name.type', share: 'entity.name.function', uint256: 'storage.type' }],
  ['barchan', 'immutable public cap: uint256;', { immutable: 'storage.type', public: 'storage.modifier', uint256: 'storage.type' }],
  ['barchan', 'require(x, "// no"); return caller;', { '"// no"': 'string', return: 'keyword.control', caller: 'variable.language' }],
  ['barchan-contract', 'view total() -> uint256 { } # all', { total: 'entity.name.function', '# all': 'comment' }],
]) {
  const found = scopes(json(contributes.grammars.find((g) => g.language === language).path), line);
  for (const [text, scope] of Object.entries(expected)) {
    assert.ok(found.get(text)?.startsWith(scope), `${language}: \`${text}\` is ${found.get(text)}, not ${scope}`);
  }
}

class Range {
  constructor(line, character, endLine, endCharacter) {
    this.start = { line, character };
    this.end = { line: endLine, character: endCharacter };
  }
}
class Uri {
  constructor(text) {
    this.text = text;
    this.scheme = text.split(':')[0];
  }
  static parse(text) {
    return new Uri(text);
  }
  toString() {
    return this.text;
  }
}
const record = (...names) =>
  class {
    constructor(...values) {
      names.forEach((name, i) => (this[name] = values[i]));
    }
  };

const handlers = {};
const providers = {};
const commands = {};
const shown = new Map();
const log = [];
const messages = [];
const on = (name) => (handler) => ((handlers[name] = handler), { dispose() {} });
const provide = (name) => (_, provider) => ((providers[name] = provider), { dispose() {} });
const documents = [];
const vscode = {
  Range,
  Uri,
  Location: record('uri', 'range'),
  Diagnostic: record('range', 'message', 'severity'),
  DiagnosticRelatedInformation: record('location', 'message'),
  DocumentSymbol: record('name', 'detail', 'kind', 'range', 'selectionRange'),
  CompletionItem: record('label', 'kind'),
  MarkdownString: record('value'),
  Hover: record('contents', 'range'),
  TextEdit: record('range', 'newText'),
  window: {
    createOutputChannel: () => ({ append: (t) => log.push(t), appendLine: (t) => log.push(t) }),
    showErrorMessage: (message) => messages.push(message),
  },
  languages: {
    createDiagnosticCollection: () => ({ set: (uri, all) => shown.set(uri.toString(), all), clear: () => shown.clear() }),
    registerDefinitionProvider: provide('definition'),
    registerReferenceProvider: provide('references'),
    registerHoverProvider: provide('hover'),
    registerCompletionItemProvider: provide('completion'),
    registerDocumentSymbolProvider: provide('symbols'),
    registerDocumentFormattingEditProvider: provide('formatting'),
  },
  workspace: {
    textDocuments: documents,
    getConfiguration: () => ({ get: (name) => ({ path: barchan, arguments: [] })[name] }),
    onDidOpenTextDocument: on('open'),
    onDidChangeTextDocument: on('change'),
    onDidSaveTextDocument: on('save'),
    onDidCloseTextDocument: on('close'),
  },
  commands: { registerCommand: (name, run) => ((commands[name] = run), { dispose() {} }) },
};

const load = Module._load;
Module._load = (name, ...rest) => (name === 'vscode' ? vscode : load(name, ...rest));
const extension = require(path.join(here, main));

/** Waits until `ready` holds, which the server's messages bring about. */
async function until(what, ready) {
  for (const begun = Date.now(); !ready(); ) {
    assert.ok(Date.now() - begun < 20_000, `${what}: ${JSON.stringify([...shown])}\n${log.join('\n')}`);
    await new Promise((resolve) => setTimeout(resolve, 10));
  }
}

async function main_() {
  const project = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), 'barchan-vscode-'));
  try {
    fs.cpSync(path.join(here, '../../examples/editor-program'), project, { recursive: true });
    const text = fs.readFileSync(path.join(project, 'contract.barchan'), 'utf8');
    const document = {
      uri: Uri.parse(`file://${project}/contract.barchan`),
      languageId: 'barchan',
      version: 1,
      text,
      getText: () => document.text,
    };
    const key = document.uri.toString();
    const errors = () => (shown.get(key) ?? []).filter((d) => d.severity === 0);
    const where = (needle, into = 0) => {
      const lines = document.text.slice(0, document.text.indexOf(needle) + into).split('\n');
      return { line: lines.length - 1, character: lines.at(-1).length };
    };
    /** Replaces a word in the document as typing does. */
    const type = (from, to) => {
      const range = { start: where(from), end: where(from, from.length) };
      document.text = document.text.replace(from, to);
      document.version += 1;
      handlers.change({ document, contentChanges: [{ range, text: to }] });
    };

    documents.push(document);
    const context = { subscriptions: [] };
    await extension.activate(context);
    assert.equal(context.subscriptions.length, 13);
    await until('the first check', () => shown.has(key));
    assert.deepEqual(errors(), []);

    type('= clamp(wanted', '= clmp(wanted');
    await until('the error', () => errors().length === 1);
    assert.equal(errors()[0].message, 'unknown name `clmp`');
    assert.deepEqual(errors()[0].range.start, where('clmp'));
    type('= clmp(wanted', '= clamp(wanted');
    await until('the correction', () => errors().length === 0);

    const target = await providers.definition.provideDefinition(document, where('= clamp(', 2));
    assert.equal(target.uri.toString(), `file://${project}/lib/limits.barchan`);
    const uses = await providers.references.provideReferences(document, where('= clamp(', 2));
    assert.equal(uses.length, 3);
    const hover = await providers.hover.provideHover(document, where('= clamp_fee(', 2));
    assert.match(hover.contents.value, /No fee is above the maximum/);
    const symbols = await providers.symbols.provideDocumentSymbols(document);
    assert.deepEqual(symbols.map((s) => s.name), ['spend', 'Till']);
    type('Fees.share(amount)', 'Fees.');
    const items = await providers.completion.provideCompletionItems(document, where('Fees.)', 5));
    assert.deepEqual(items.map((i) => i.label), ['share']);
    type('clamp_fee(Fees.)', 'clamp_fee( Fees.share(amount) )');
    const edits = await providers.formatting.provideDocumentFormattingEdits(document);
    assert.equal(edits[0].newText, text);

    // A result for an older version is dropped. The check that this very text causes is not.
    type('= clamp(wanted', '= clamp(wantd');
    document.version += 1;
    const before = log.length;
    await until('the check of the older version', () => log.slice(before).some((l) => l.includes(': 1 errors')));
    assert.deepEqual(errors(), []);
    document.version -= 1;

    await commands['barchan.restart']();
    await until('the check after a restart', () => errors().length === 1);
    await extension.deactivate();
    assert.equal(shown.size, 0);
    assert.deepEqual(messages, []);
    console.log('ok: the manifest, 3 grammars, and a session with 6 kinds of request');
  } finally {
    fs.rmSync(project, { recursive: true });
  }
}

main_().catch((error) => {
  console.error(error);
  process.exit(1);
});

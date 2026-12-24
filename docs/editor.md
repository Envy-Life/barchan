# Formatting and editors

## Format source files

```sh
barchan fmt                # every .rt, .barchan and CONTRACT file below the current directory
barchan fmt --check src    # write nothing; exit 4 with category `unformatted` if a file would change
```

A directory is searched without its hidden entries, its symbolic links and its `out` and `target` directories. A file that does not parse is reported and stays as it is, and the other files are still formatted.

`.rt` files go through Rattle's own formatter, which `scripts/setup-toolchain.sh --rattle` builds (or `--only rattle-format` later). The other two need no toolchain.

No layout is trusted. `barchan fmt` reads its result again and refuses it unless every token and comment is still there, in order. For a `CONTRACT` the plan must also be the same. So formatting cannot change what a program does, but it moves lines, and the published Yul names the line of each function in a comment.

A file is replaced in one step, and only if it did not change meanwhile. One that you may not write is refused, and so is one with several hard links, because its other names would keep the old text. A symbolic link stays a link.

In a `.barchan` file each statement and declaration has a line of its own, a level is four spaces, and there is at most one blank line in a row. You decide where a long statement breaks: the formatter keeps those breaks, indents what follows them and never breaks a line itself. A block of at most one statement stays on its line if you wrote it so and it ends by column 120.

## Edit with a language server

`barchan lsp` speaks the [Language Server Protocol](https://microsoft.github.io/language-server-protocol/) on standard input and output. It checks the text in the editor, saved or not. Its checks are advice while typing. Only `barchan build` gives a verdict.

| | `.barchan` | `.rt` | `CONTRACT` |
| --- | --- | --- | --- |
| Errors | the compiler's own checker | Rattle's front end, then a proof trial | syntax and names |
| Definition, references, hover, completion, symbols | yes | yes | yes |
| Formatting | yes | yes, with `rattle-format` | yes |
| Needs | nothing | one `barchan build` of the project | nothing |

A name leads to the declaration that it means where it stands. Two files can declare a helper of the same name, and an import can rename one. From the declaration of an `item`, "go to definition" leads to the Rattle function that is proved. In a [workspace](workspaces.md), imports and items lead into its libraries.

A project whose workspace has an outdated `barchan.lock` shows that on its open files, because `barchan build` would refuse it. The note goes when the lock or the library is right again.

A goal that the proof trial leaves unproved is explained at the same place and in the same words as in [`barchan build`'s report](diagnostics.md).

An error is shown only on the text that was checked. Correcting it clears it, in every file it reached, and leaves the others. In a `.rt` file a proof error is cleared as soon as you edit, before the new proof trial ends, so an empty list can also mean "not checked yet". The server logs a message when the trial ends. While the published build is older than the saved file, the file has a note that says so.

### Limits

- A `.barchan` file shows the first syntax error, and one error for each function, constructor, declaration or import. Correct it to see the next one in the same place. What follows only from a gap, such as an unknown name whose declaration does not parse, is not reported.
- A file whose braces do not match shows only its syntax error.
- A `.barchan` file is checked as part of each `contract.barchan` beside it or above it that imports it. Without one it is checked by itself. A mistake in another program that imports it does not show until one of that program's files is open.
- Whether an `item` matches the proved function is checked by `barchan build`, not in the editor.
- Rattle's front end runs 50 ms after an edit in a `.rt` file, and once types pass, a proof trial runs 400 ms later. Until the project's first build the file has a warning that says so. The checks run in the project's `.barchan/editor/`.
- A `.rt` field's name leads nowhere, because that needs the type of the value.
- A file under `src/` that cannot be read, such as a dangling link, stops the checks of a Rattle crate while it is there. The open files say which.
- The crate of a workspace library is not checked in the editor. Build a member that uses it.
- There is no rename.

## VS Code

The extension in [`editors/vscode`](../editors/vscode/) has no dependencies. Link it into VS Code's extensions and reload the window:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/barchan
```

It runs `barchan` from `PATH`. Set `barchan.path` to use another one, and `barchan.arguments` to pass flags such as `--formatter`. "Barchan: Restart the Language Server" starts it again after an update. It does not run in an untrusted workspace, because the server runs the project's own build of Rattle.

## Other editors

Any client works if it runs `barchan lsp` for the three kinds of files. The server ignores the client's language names. It finds the project from each file's path.

Neovim 0.11 or later, in `init.lua`:

```lua
vim.filetype.add({
  extension = { rt = 'rattle', barchan = 'barchan' },
  filename = { CONTRACT = 'barchan-contract' },
})
vim.lsp.config('barchan', {
  cmd = { 'barchan', 'lsp' },
  filetypes = { 'rattle', 'barchan', 'barchan-contract' },
  root_markers = { 'barchan.json', '.git' },
})
vim.lsp.enable('barchan')
```

Helix, in `languages.toml`:

```toml
[language-server.barchan]
command = "barchan"
args = ["lsp"]

[[language]]
name = "barchan"
scope = "source.barchan"
file-types = ["barchan"]
comment-token = "//"
roots = ["barchan.json"]
language-servers = ["barchan"]

[[language]]
name = "rattle"
scope = "source.rattle"
file-types = ["rt"]
comment-token = "//"
roots = ["barchan.json"]
language-servers = ["barchan"]
```

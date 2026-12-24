# RFC 0031 evidence: formatting and editors

These are the results of [`barchan fmt` and `barchan lsp`](../../../../docs/editor.md) on one machine (x86-64 Linux, with other builds running). They cover the first acceptance item of [RFC 0031](../../../../docs/rfcs/0031-dx.md). Checks in the editor are advice: none of this is a proof about a contract.

| Claim | Result | Command |
| --- | --- | --- |
| A layout is stable, keeps every token and comment, and compiles to the same Yul | 406 `.barchan` files, each as it is and with its layout disturbed. 6 show a syntax error on purpose and are refused by name. Of the other 800 texts, 403 changed, and a second run changed none. The 313 files that compile without a Rattle export give the same Yul, apart from its line comments. An edited number changes the Yul | `cargo test --locked --test format` |
| Proved builds keep their bytes after formatting | The token and `examples/editor-program`: same MIR, creation code and runtime | `cargo test --locked --test format -- --ignored` |
| An error follows the unsaved text, across files | [`session.txt`](session.txt), below | `BARCHAN_LSP_TRANSCRIPT=NEW_FILE cargo test --locked --test lsp_programs mixed -- --ignored --nocapture` |
| The editor's checker agrees with the compiler | Of 347 programs, 264 have no error in either and 83 show the compiler's error | `cargo test --locked --test lang_analysis -- --nocapture` |
| The compiler's output did not change | All 389 `.barchan` files of `17d8b88`, in both profiles: same Yul or same error | [`compare-yul.sh`](compare-yul.sh)` BASE_CHECKOUT` |
| The tests notice a stale result | 4 mutants, each caught ([`mutants.txt`](mutants.txt)) | [`mutants.sh`](mutants.sh)` COPY_OF_THE_CHECKOUT` |
| The VS Code client works with the server | Its manifest, 3 grammars and a session with 6 kinds of request, in Node with a stand-in for VS Code | `node editors/vscode/test.js target/debug/barchan` |

Commands with `--ignored` need Rattle: run `scripts/setup-toolchain.sh --rattle` and set its `--env`.

## The session

The project is a copy of [`examples/editor-program`](../../../../examples/editor-program/): a Rattle crate, `contract.barchan` and two libraries that each declare `clamp` and `share`. The contract imports one `clamp` as `clamp_fee`. In `session.txt`, `->` is a message to the server, `<-` is one from it, and `/project` stands for the project's path. Nothing is saved to disk.

1. The three files open without errors, after a real `barchan build`.
2. Three mistakes follow. `src/lib.rt` gets two proof errors, because the added 1 can overflow and breaks the postcondition. `contract.barchan` gets a type error. Renaming `clamp` in `lib/limits.barchan` puts a second error in `contract.barchan`, at the import.
3. Correcting the rename clears the import's error and leaves the type error and both proof errors. Each later correction also clears only its own.
4. `clamp` leads to `lib/limits.barchan`, `clamp_fee` to `lib/fees.barchan`, and the item `spend` to `src/lib.rt`. After `window.`, completion offers `least` and `most`.

An edit reached its proof errors in 1.0 to 1.7 s over three runs. An edit of one `.barchan` file reached the error in another in about 51 ms, of which 50 ms is the pause after typing.

## Not shown

`barchan fmt --check` over `rattle/examples`, `compat`, `tests/fixtures` and `examples` would change 50 of 420 files. They keep their layout because evidence records their digests, so CI does not run that check on this repository.

The client was not run in VS Code itself, and the Neovim and Helix settings were not tried. No person used any of it for a day's work.

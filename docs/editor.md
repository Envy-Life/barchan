# Formatting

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

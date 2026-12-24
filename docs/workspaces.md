# Share a library between projects

A workspace is a directory of `barchan.json` projects that use the same libraries. One lock file says which version of each library and tool they are built with. A changed library therefore can't reach a contract unless someone commits the new lock. [`examples/team-workspace`](../examples/team-workspace) is a complete one.

```text
barchan-workspace.json     the libraries and the member projects
barchan.lock               written by `barchan workspace lock`; commit it
libs/limits/               a library: limits.barchan, src/lib.rt, proofs/
apps/gate/                 a project that imports "../../libs/limits/limits.barchan"
apps/till/                 another
apps/beacon/               a project that uses no library
```

```json
{
  "schema": "barchan.workspace/1",
  "libraries": { "limits": "libs/limits" },
  "members": ["apps/gate", "apps/till", "apps/beacon"]
}
```

No listed directory may contain another or be a link. None may be in a second workspace below this one.

## Libraries

A library is a directory of `.barchan` files. It has no `barchan.json`. A member imports a file by its relative path, and a library may import from another one the same way.

A library can also hold a proved crate: `src/lib.rt`, with `proofs/`, `lemmas/` and `specs/` if it needs them. The library's name in the workspace file is then the crate's name. An [`item`](language.md) that one of its files declares is a function of that crate, so every member that imports the file gets the same proved function. All items of a program must come from one crate: either the project's own or one library's.

Hidden files and editor backups, such as `.draft.barchan` and `limits.barchan~`, are not part of a library, and a member can't import them. Every other `.barchan` and crate file needs a UTF-8 name.

## The lock

`barchan workspace lock` records the SHA-256 of every `.barchan` and crate file of each library, and the pinned version of each tool. No other command writes the lock. To see whether it is current, run `barchan workspace lock --check`.

`build`, `test`, `client-test`, `status --check`, `evidence`, `verify`, `translate --program`, `workspace build` and `workspace test` compare the lock with what they read. They fail with [`lock_mismatch`](diagnostics.md#categories-and-exit-codes) and exit code `12` if:

- a file of a library that the project uses was edited, added or removed, or the library was renamed or moved;
- a pinned tool version differs, for every member;
- the project imports a file that is in no library, or uses a library without being a member;
- the project's `SETS` names something outside the project, except for a crate that is another member;
- there is no `barchan.lock`, or it can't be read.

`watch` compares it before every build too, but it reports the failure in its output and waits for the next edit, so its own exit code stays `0`. `barchan test` is for crates only, and refuses a program with exit code `4` before it looks at the lock: test a program with `client-test` or `workspace test`.

The message names the library and the files. If the change is intended, run `barchan workspace lock` and commit the lock with it.

[`SETS`](../src/scenarios/sets.rs) names the other contracts of a multi-contract call matrix. A `crate` may be another member of the workspace, since its own build compares the lock. A library isn't one: it has no artifacts. The two files of a `solidity` set must be inside the project, because the lock records only `.barchan` and crate files. So a project like this repository's [`pool`](../rattle/examples/pool/SETS) needs its two tokens as members beside it, and its own copy of `TokenDouble.sol` and `double.ORACLE`.

A standalone project outside any workspace may read only its own directory. In particular, a link to a file elsewhere is refused, whether it stands for a source, the `SPEC`, the oracle, `VECTORS`, `SCENARIOS` or `SETS`. Foundry tests are not covered: Forge reads what they and `foundry.toml` name. `check`, plain `status`, `trace` and `debug` don't need a current lock, because they build and vouch for nothing. [`fmt`](editor.md) doesn't either, but a library that it changes needs a new lock. Crates inside this repository's `rattle/` have no `barchan.json`; their `BUILD.bazel` says what they read, and the lock doesn't apply to them.

The tools in the lock are the versions that Barchan and its Rattle module pin, not digests of the programs on this machine. Each program is asked for its version when something runs it: solc in every build, Bazel in every `workspace build` and `workspace test` that needs Rattle, and Anvil and Forge in tests. `workspace lock --check` starts none of them.

The lock protects against changes that nobody noticed. It does not stop someone who can edit both a library and the lock, so review both. It doesn't cover the project's own files, which Git already records.

## Build and test

```sh
barchan workspace build    # build what changed
barchan workspace test     # then run every test
```

Only a build and its artifacts are ever `reused`. No test result is: `workspace test` runs every test of every member each time. Each member gets one line that says what happened and why:

```text
apps/gate: built (changed: ../../libs/limits/limits.barchan, ../../libs/limits/src/lib.rt), call matrix none (a program has none), client tests passed (always run)
apps/beacon: reused (sources, tools and artifacts are unchanged), call matrix passed (always run), client tests none (no foundry.toml)
```

A member's build is reused only if its artifacts are intact, its `build.json` has the digests of its sources, the lock vouches for the libraries it came from, and the tools are those of that build: their versions, the `barchan` binary, and the files of the Rattle module that decide a proof, such as `defs.bzl`. File times don't matter. Rattle's own checkout and compiler are not compared. A build checks the compiler against its pin, so a reused one was made with the pinned compiler. The record is in the member's ignored `.barchan/`, so a new clone builds everything, though Bazel can take a proof of the same sources from its cache on this machine. To prove without that cache, run `barchan build --no-cache` in the member. `evidence` and `verify` never read it. `--clean` repeats every build. `--jobs N` runs N members at the same time, each with its own Bazel.

The tests of a member are:

- for a crate, the call matrix of `barchan test`. It first repeats the proof from Bazel's cache;
- for any member with a `foundry.toml`, its own Foundry tests. They run on a fork of a disposable Anvil node where the build is deployed, at the address in the environment variable `BARCHAN_ADDRESS`. The constructor can't take arguments.

A program without a `foundry.toml` has no tests, and its line says so.

The `FOUNDRY_*` and `DAPP_*` variables of your shell don't reach Forge, because they could leave out a failing test. Three files still can: the project's `foundry.toml`, a `.env` beside it, and `~/.foundry/foundry.toml` on the machine, whose settings apply where the project's file is silent. Forge has no option to ignore the last two. The report of `client-test` names each test that ran.

Members may have the same name, since each has its own build directory and artifacts. The output directory must be a real one: `workspace build` and `workspace test` refuse a member whose `out` is a link, since two members could then replace each other's artifacts.

Several runs may use one workspace at the same time. To stop one, press Ctrl-C, or signal its process group, as in `kill -INT -- -PGID`. A signal to the `barchan` process alone leaves the Anvil and Forge that it started running.

If an artifact directory has lost its `build.json`, no build replaces it, even with `--clean`: nothing shows that its files are Barchan's. Look at what it holds, delete it and build again.

## Disk space and cleaning up

Each member that needs Rattle has a Bazel output directory of 2 to 5 GB under `~/.cache/bazel`, and a Bazel server that stops by itself after some idle hours. The installer leaves one such directory and server too. All projects share the cache of proofs in `~/.cache/barchan/bazel-cache`, which grows to about 6 GB and can be deleted at any time. To free the space of one project, run this in it:

```sh
(cd .barchan/workspace/rattle && "$BARCHAN_BAZEL" clean --expunge)
```

That stops the server too, and the next build takes as long as a first one, less what the shared cache holds. To remove Barchan, do this in every project, then delete the installed directory and `~/.cache/barchan`. The latter holds the compiled Rattle compiler, which takes hours to make again.

## Continuous integration

[`ci.sh`](../examples/team-workspace/ci.sh) checks the lock, builds and tests every member, and packages and verifies the evidence of one. It needs only the committed files and `barchan` on `PATH`. The example's [workflow](../examples/team-workspace/.github/workflows/barchan.yml) runs it on a runner with an [installed Barchan](first-contract.md).

Commit everything except `out/` and `.barchan/`. A second developer or a runner then gets the same artifacts, byte for byte.

A reviewer needs the whole workspace to run `barchan verify` on a project that uses a library, because its evidence is checked against the library's sources too.

`scripts/team-workflow-check.sh` demonstrates all of this with real builds. [Its last output](../verification/evidence/rfc-0031/team/README.md) is committed.

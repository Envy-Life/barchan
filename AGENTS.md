# Working on rattle-evm

For Wave 2, read the [four-PR plan](docs/rfcs/wave-2.md) and your assigned RFC first. Use one branch and one implementation PR per row. The Wave 1 assignments apply only to the earlier work.

This is a local compiler experiment. Start with [RFC 0001](docs/rfcs/0001-counter.md) for the accepted subset, call matrix and proof assumptions. Use the [README](README.md) for toolchain setup.

## Wave 1 runs in parallel

Before implementing RFCs 0002–0005, read the [ownership and integration guide](docs/rfcs/wave-1.md) and your assigned RFC. Work in a separate checkout. Other agents are changing adjacent compiler stages. Preserve their changes and keep shared registration edits in a separate commit.

- [0002 · Storage](docs/rfcs/0002-stored-counter.md) owns shared dispatch and integration.
- [0003 · Callers](docs/rfcs/0003-caller.md) owns caller policy, address encoding and sender tests.
- [0004 · Arithmetic](docs/rfcs/0004-arithmetic.md) owns MIR, arithmetic emission and source guard proofs.
- [0005 · Verification](docs/rfcs/0005-runtime-proof.md) owns the standalone runtime proofs.

Each RFC has an independent starting fixture. Do not wait for a sibling PR to begin. Report the base revision, remaining wiring, commands run and unverified claims at handoff.

## Task guides

| Task | Read |
| --- | --- |
| Write or review Rust | [Rust standard](docs/standards/rust.md) |
| Simplify Rust while preserving behavior | [rattle-cognitive-rust](.agents/skills/rattle-cognitive-rust/SKILL.md) |
| Review a change or design against its objective | [rattle-review](.agents/skills/rattle-review/SKILL.md) |
| Propose or revise a compiler milestone | [rattle-rfc](.agents/skills/rattle-rfc/SKILL.md) |

## Where changes belong

- `rattle/export/src/main.rt` reads binary MIR with the pinned Rattle reader. Keep its text format in sync with the Rust parser. Search [src/](src/) for the `rattle-evm-mir` schema. Preserve unsupported operations for diagnostics.
- `rattle/defs.bzl` connects the crate proof to the export. The Rust generator writes a separate guard crate to prove that admitted inputs meet the precondition. Edit generators, never their output in `rattle/gen/` or `out/`.
- Treat `vendor/rattle` as a pinned submodule. For a deliberate upgrade, check the gitlink, `RATTLE_REVISION`, `rattle/COMPILER_HASH` and the [real export fixture](tests/fixtures/) together. The compiler source hash and Git revision identify different things.

## Choose checks by the claim

Run commands from the repository root. Keep EVM runs on the disposable loopback Anvil node.

Report which checks ran and what remains unverified. Rattle proves the source function and guard obligations under its MIR semantics. Correspondence between checked and exported MIR, the translator, ABI wrapper, solc and EVM execution remain outside that proof.

For Rust edits, run `cargo test --locked`, `cargo clippy --locked --all-targets -- -D warnings` and `cargo fmt --all -- --check`. Separate pre-existing differences from the change.

### Proof and execution

With the [toolchain ready](README.md#run-the-experiment) (`target/debug/rattle-evm doctor` checks it), run the examples. `add_two` changes the offset and catches a hard-coded successor. `steps` exports two functions into one contract. `stored_counter` and `stored_add_two` wrap the step in a storage contract and test it with mined transactions. `caller_a` and `caller_b` restrict the step to one fixed caller; their addresses differ only above the low 128 bits. Use a fresh output root to preserve existing artifacts.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
target/debug/rattle-evm test rattle/examples/counter --out "$scratch"
target/debug/rattle-evm test rattle/examples/add_two --out "$scratch"
target/debug/rattle-evm test rattle/examples/steps --out "$scratch"
target/debug/rattle-evm test rattle/examples/stored_counter --out "$scratch"
target/debug/rattle-evm test rattle/examples/stored_add_two --out "$scratch"
target/debug/rattle-evm test rattle/examples/caller_a --out "$scratch"
target/debug/rattle-evm test rattle/examples/caller_b --out "$scratch"
```

`cargo test --locked -- --ignored` with `RATTLE_EVM_SOLC` and `RATTLE_EVM_ANVIL` set also runs the storage and caller matrices on the fixtures without Rattle, including mutant runtimes that each matrix must reject. That run is unchecked.

For rejection and publication changes, run `scripts/failure-cases.sh` after the counter in the same environment. It clears `rattle/scratch/` and `.toolchain/failure-cases/` and temporarily replaces `rattle/COMPILER_HASH`, restoring it on exit. Check for local work there first, run it alone and verify the pin afterwards.

### Replay without Rattle

With solc and Anvil installed by `scripts/setup-toolchain.sh`, replay the real export. The manifest stays `unchecked`. Replay skips the Rattle host run.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
fixture=$(find tests/fixtures -name real-counter.txt -print)
target/debug/rattle-evm translate "$fixture" --out "$scratch"
target/debug/rattle-evm test-artifacts "$scratch/counter" --oracle rattle/examples/counter/ORACLE
```

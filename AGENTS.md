# Working on rattle-evm

For Wave 2, read the [four-PR plan](docs/rfcs/wave-2.md) and your assigned RFC first. Use one branch and one implementation PR per row. The Wave 1 assignments apply only to the earlier work.

This is a local compiler experiment. Start with [RFC 0001](docs/rfcs/0001-counter.md) for the accepted subset, call matrix and proof assumptions. RFCs 0002–0005 extend it with storage, a caller policy, `u16` branches and bytecode proofs; [RFC 0009](docs/rfcs/0009-wave-1-integration.md) reviews the combined tree. The Wave 2 RFCs build on that toward a fixed-supply ERC-20. The [RFC index](docs/rfcs/README.md) shows how they fit together, defines the shared terms and lists deferred work. Use the [README](README.md) for toolchain setup.

## Task guides

| Task | Read |
| --- | --- |
| Write or review Rust | [Rust standard](docs/standards/rust.md) |
| Simplify Rust while preserving behavior | [rattle-cognitive-rust](.agents/skills/rattle-cognitive-rust/SKILL.md) |
| Review a change or design against its objective | [rattle-review](.agents/skills/rattle-review/SKILL.md) |
| Propose or revise a compiler milestone | [rattle-rfc](.agents/skills/rattle-rfc/SKILL.md) |
| Change or rerun a runtime proof | [verification README](verification/README.md) |

## Where changes belong

- `rattle/export/src/main.rt` reads binary MIR with the pinned Rattle reader. Keep its text format in sync with the Rust parser. Search [src/](src/) for the `rattle-evm-mir` schema. Preserve unsupported operations for diagnostics.
- `rattle/defs.bzl` connects the crate proof to the export. The Rust generator writes a separate guard crate to prove that admitted inputs meet the precondition. Edit generators, never their output in `rattle/gen/` or `out/`.
- Treat `vendor/rattle` as a pinned submodule. For a deliberate upgrade, check the gitlink, `RATTLE_REVISION`, `rattle/COMPILER_HASH` and the six real export fixtures together: [`real-counter.txt`](tests/fixtures/README.md), [`arithmetic/real-quote.txt` and `arithmetic/real-quote_alt.txt`](tests/fixtures/arithmetic/README.md), [`contract/real-balance_math.txt` and `contract/real-balance_math_alt.txt`](tests/fixtures/contract/README.md), and [`token/real-token.txt`](tests/fixtures/token/README.md). The compiler source hash and Git revision identify different things.

## Choose checks by the claim

Run commands from the repository root. Keep EVM runs on the disposable loopback Anvil node.

Report which checks ran and what remains unverified. Rattle proves the source function and guard obligations under its MIR semantics. Correspondence between checked and exported MIR, the translator, dispatcher, wrappers, solc and EVM execution remain outside that proof.

For Rust edits, run `cargo test --locked`, `cargo clippy --locked --all-targets -- -D warnings` and `cargo fmt --all -- --check`. Separate pre-existing differences from the change.

### Proof and execution

With the [toolchain ready](README.md#run-the-experiment) (`target/debug/rattle-evm doctor` checks it), run the examples. `add_two` changes the offset and catches a hard-coded successor. `steps` exports two functions into one contract. `stored_counter` and `stored_add_two` wrap the step in a storage contract and test it with mined transactions. `caller_a` and `caller_b` restrict the step to one fixed caller; their addresses differ only above the low 128 bits. `quote` and `quote_alt` compile a checked `u16` branch and test every 16-bit input. `balance_math` and `balance_math_alt` call `u128`-limb functions on `uint256` words through an `EVM.json` version 2 plan and test the inputs listed in `VECTORS`; the alternate crate swaps the returned words. `ledger` and `ledger_alt` keep a supply and a balance mapping, emit `Moved` and run a constructor, then replay the transactions in `SCENARIOS` against a ledger model; the alternate crate moves both storage roots. `token` and `token_alt` are a fixed-supply ERC-20 on the same plan, with an allowance map, tested on hand-derived sequences and two seeded histories against the token model; the alternate crate moves all three roots. Use a fresh output root to preserve existing artifacts.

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
target/debug/rattle-evm test rattle/examples/quote --out "$scratch"
target/debug/rattle-evm test rattle/examples/quote_alt --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math_alt --out "$scratch"
target/debug/rattle-evm test rattle/examples/ledger --out "$scratch"
target/debug/rattle-evm test rattle/examples/ledger_alt --out "$scratch"
target/debug/rattle-evm test rattle/examples/token --out "$scratch"
target/debug/rattle-evm test rattle/examples/token_alt --out "$scratch"
```

`cargo test --locked -- --ignored` with `RATTLE_EVM_SOLC` and `RATTLE_EVM_ANVIL` set also runs the storage, caller, contract-plan, ledger and token matrices without Rattle, compares the Solidity reference token with the token model, including mutant runtimes that each matrix must reject, and checks the recorded storage layout against solc. That run is unchecked.

For rejection and publication changes, run `scripts/failure-cases.sh` after the counter in the same environment. It clears `rattle/scratch/` and `.toolchain/failure-cases/` and temporarily replaces `rattle/COMPILER_HASH`, restoring it on exit. Check for local work there first, run it alone and verify the pin afterwards.

### Runtime proofs

RFC 0005 proves the exact `counter` and `add_two` runtime bytes against checked addition in Lean. It needs the pinned Lean toolchain and no Bazel. See the [verification README](verification/README.md) for setup, the negative controls and the Anvil comparison.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
target/debug/rattle-evm translate tests/fixtures/real-counter.txt --out "$scratch"
target/debug/rattle-evm translate tests/fixtures/add_two.txt --out "$scratch"
verification/check.sh "$scratch/counter"
verification/check.sh "$scratch/add_two"
verification/mutants.sh "$scratch/counter" "$scratch/add_two"
```

The theorems cover those two runtimes only. Wrapped and `u16` contracts rely on the call matrices above.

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

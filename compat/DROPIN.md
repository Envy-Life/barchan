# Drop-in check

RFC 0029, COMPAT2. One Foundry suite and one JavaScript client run against every mix of Solidity and Barchan contracts. X and Y are tokens and P is the pool. Only the artifact paths change between runs.

## Run it

From the repository root, on x86-64 Linux with Rust, Node 22 or later, npm and Python 3.9 or later:

```bash
scripts/setup-toolchain.sh --evm-only
scripts/setup-toolchain.sh --only foundry
python3 -I compat/run-dropin.py --out out/dropin
```

`--out` must name a new or empty directory. The last command builds `barchan`, then the pool and the token in both solc profiles from their [saved MIR exports](../tests/fixtures/README.md). These builds are unchecked: no proof ran on them. CI runs the same command.

To use proved builds instead, name a directory of published ones for each profile:

```bash
cargo run --locked -- build rattle/examples/pool --out out/proved/default
cargo run --locked -- build rattle/examples/token --out out/proved/default
cargo run --locked -- build rattle/examples/pool --out out/proved/optimized --profile optimized
cargo run --locked -- build rattle/examples/token --out out/proved/optimized --profile optimized
python3 -I compat/run-dropin.py --artifacts default=out/proved/default --artifacts optimized=out/proved/optimized --out out/dropin-proved
```

These builds need the [full toolchain](../README.md#run-the-full-experiment). The run refuses a directory that records no proof, has the wrong profile, was built from another `CONTRACT` or doesn't recompile to its own bytes. A profile without `--artifacts` uses unchecked builds. The first lines of the output and `barchan_proofs` in the summary say which builds record a proof. The run reads that record and doesn't check the proof again.

npm installs ethers into the output directory from `compat/client/package-lock.json`, without install scripts. This may use the network. Nodes listen on loopback only, on free ports, and stop with the run. After `barchan` is compiled, a run uses about 100 seconds of CPU time.

`summary.json` holds every result, and `runs/<profile>/<binding>/client.json` the raw observations. A binding such as `SBS` lists X, Y and P in order, with `S` for Solidity and `B` for Barchan. The exit code is 0 only when all 16 runs and all 56 controls did what they should.

To run the Foundry suite alone on artifacts from that run:

```bash
tokens=$PWD/out/dropin/barchan/default/token.json
COMPAT_X=$tokens COMPAT_Y=$tokens COMPAT_P=$PWD/out/dropin/barchan/default/pool.json \
  .toolchain/bin/forge test --root compat/foundry --use "$PWD/.toolchain/bin/solc-0.8.30"
```

## What it checks

- **Callers in both directions.** With `B` for P and `S` for X and Y, a Barchan pool calls Solidity tokens. In every run with `B` for P, the Solidity [router](foundry/src/Router.sol) calls a Barchan pool by type, by low-level call and in `try`/`catch`.
- **[Foundry suite](foundry/test/DropIn.t.sol).** Hand-derived results for swaps, refusals, liquidity, other callers and reserves, with Y deployed above and below X. It checks raw return and revert bytes, ordered logs and storage words.
- **[Client](client/client.mjs).** ethers deploys from each artifact's ABI and bytecode, and decodes receipts and the router's error. The client reads every pool field, two token balances and an allowance at the slots in `storageLayout`. It finds the source lines that refused a minimum of 907 and a second seed. It also compares raw logs and outputs with expected bytes built without the artifact.
- **Rollback.** The pool is left with less Y than its reserve says, so a payout fails inside the real token after another transfer succeeded. This covers a swap in each direction and a burn, whose first payout succeeds. No storage word of X, Y or P that the checks read may change. For the swap of X for Y and the burn, the client also checks that no log remains. The client's call trace shows that the first transfer succeeded. The failure also runs inside a transaction that succeeds. Once the Y is back, the same call goes through. Reverts by an outer caller after a complete swap or transfer are checked in the same way.
- **Comparison.** Every run's raw observations must equal those of the all-Solidity default run: outputs, statuses, logs, storage words, token balances, wei and the traced calls. Test sources and test bytecode must have the same digest after every run.
- **Controls.** Each of 12 controls changes one field in a copy of one artifact, and exactly the expected checks must fail. Two more use a wrong pool: one charges no fee and pays 909, and the other ignores a failed token call. All 14 run in both profiles, on all-Solidity and on all-Barchan contracts.

The script lists the tests and checks by name, so a deleted one fails the run.

## Addresses

A fresh node and a fixed deployment order give each role the same address in every run, so observations are compared without translating addresses. `addresses` in each `client.json` lists them.

## Differences between the artifacts

- Barchan's token names its fields `supply`, `balances` and `allowances`; the Solidity token uses `totalSupply`, `balanceOf` and `allowance`. The client finds the balance mapping by its reported type and records the label.
- Barchan's artifact has no solc `metadata`, so the source text comes from its `sources` field. `declaringSource` in [sourcemap.mjs](client/sourcemap.mjs) reads both shapes.
- In Solidity the failing instruction maps to the `require`. In Barchan's default profile it maps to the `item swap_settle` declaration, and the statement that called it is one frame out. The client reports both frames. The optimized profile writes the item's arithmetic in place, so the instruction maps to the statement itself. A Barchan `require`, such as the one that refuses a second seed, maps to itself.

## Limits

- The checks cover the calls listed here on one local Anvil version. They are not a proof.
- Only the token and the pool, which are `CONTRACT` crates, are covered. `barchan foundry-artifact` also takes a `.barchan` program, but maps its code to the published Yul rather than the source.
- Gas and code size differ and are not compared.
- Neither the pool nor the token declares a custom error, so error decoding is shown only for the Solidity router's own errors.
- The source-map decoder is a small one written from the [solc documentation](https://docs.soliditylang.org/en/v0.8.30/internals/source_mappings.html). The Truffle package we looked at is deprecated. The same code reads both languages.
- Forge records the logs of reverted frames too, so only the client checks that a failed call leaves no log.
- `forge` reads only the bytecode fields. ABI, layout and source-map corruption is noticed by the client alone.
- The router and tests are always built without the optimizer. The profile applies to X, Y and P.

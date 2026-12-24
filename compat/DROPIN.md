# Drop-in check

RFC 0029 (COMPAT2) and RFC 0036 (LIB1, LIB2 and LIB3). The same Foundry tests and JavaScript clients run against Solidity and Barchan contracts. Only the artifact paths change between runs, and for a token its few lines of configuration.

| Group | Contracts | Mixes | Tests | Client |
| --- | --- | --- | --- | --- |
| `exchange` | Tokens X and Y, pool P | all 8 | [22](foundry/test/DropIn.t.sol) | [`client.mjs`](client/client.mjs), 11 checks |
| `route` | The same, [vault](../rattle/examples/share_vault/contract.barchan) V and [router](../rattle/examples/vault_router/contract.barchan) R | 8: every mix of V and R, with X, Y and P all in one language or the other | [10](foundry/test/Route.t.sol) | [`route.mjs`](client/route.mjs), 9 checks |
| `cash`, `points` | One [library](../lib/README.md) token each: [`cash_token`](../rattle/examples/cash_token/contract.barchan) or [`points_token`](../rattle/examples/points_token/contract.barchan) | 2 each | [9, the same for both](foundry/test/Token.t.sol) | none |
| `collectible` | The ERC-721 [collectible](../rattle/examples/collectible/contract.barchan) | 2 | [10](foundry/test/Collectible.t.sol) | [`collectible.mjs`](client/collectible.mjs), 9 checks |
| `assets` | The ERC-1155 [multi-asset contract](../rattle/examples/multi_asset/contract.barchan) | 2 | [14](foundry/test/Assets.t.sol) | [`assets.mjs`](client/assets.mjs), 10 checks |

Each mix runs in both `solc` profiles, which makes 48 runs.

## Run it

From the repository root, on x86-64 Linux with Rust, Node 22 or later, npm and Python 3.9 or later:

```bash
scripts/setup-toolchain.sh --evm-only
scripts/setup-toolchain.sh --only foundry
python3 -I compat/run-dropin.py --out out/dropin
```

`--out` must name a new or empty directory. The last command builds `barchan`, then the pool and the token in both solc profiles from their [saved MIR exports](../tests/fixtures/README.md). These builds are unchecked: no proof ran on them. The other contracts are programs without Rattle items, so `barchan build` compiles them from their source with nothing but `solc`. CI runs the same command.

To use proved builds of the pool and the token instead, name a directory of published ones for each profile:

```bash
cargo run --locked -- build rattle/examples/pool --out out/proved/default
cargo run --locked -- build rattle/examples/token --out out/proved/default
cargo run --locked -- build rattle/examples/pool --out out/proved/optimized --profile optimized
cargo run --locked -- build rattle/examples/token --out out/proved/optimized --profile optimized
python3 -I compat/run-dropin.py --artifacts default=out/proved/default --artifacts optimized=out/proved/optimized --out out/dropin-proved
```

These builds need the [full toolchain](../README.md#run-the-full-experiment). The run refuses a directory that records no proof, has the wrong profile, was built from another `CONTRACT` or doesn't recompile to its own bytes. A profile without `--artifacts` uses unchecked builds. The first lines of the output and `barchan_proofs` in the summary say which builds record a proof. The run reads that record and doesn't check the proof again.

npm installs ethers into the output directory from `compat/client/package-lock.json`, without install scripts. This may use the network. Nodes listen on loopback only, on free ports, and stop with the run. After `barchan` is compiled, a run uses about 140 seconds of CPU time.

`summary.json` holds every result, and `runs/<group>/<profile>/<binding>/client.json` the raw observations. A binding such as `SBS` lists X, Y and P (then V and R) in order, with `S` for Solidity and `B` for Barchan. The exit code is 0 only when all 48 runs and all 160 controls did what they should.

To run one group's tests alone on artifacts from that run:

```bash
tokens=$PWD/out/dropin/barchan/default/token.json
COMPAT_X=$tokens COMPAT_Y=$tokens COMPAT_P=$PWD/out/dropin/barchan/default/pool.json \
  .toolchain/bin/forge test --root compat/foundry --use "$PWD/.toolchain/bin/solc-0.8.30" --match-contract DropInTest
```

`RouteTest` also takes `COMPAT_V` and `COMPAT_R`. `TokenTest` takes `COMPAT_T` and the variables listed at its top. `CollectibleTest` and `AssetsTest` take only `COMPAT_T`.

## What it checks

### The exchange group

- **Callers in both directions.** With `B` for P and `S` for X and Y, a Barchan pool calls Solidity tokens. In every run with `B` for P, the Solidity [router](foundry/src/Router.sol) calls a Barchan pool by type, by low-level call and in `try`/`catch`.
- **[Foundry suite](foundry/test/DropIn.t.sol).** Hand-derived results for swaps, refusals, liquidity, other callers and reserves, with Y deployed above and below X. It checks raw return and revert bytes, ordered logs and storage words.
- **[Client](client/client.mjs).** ethers deploys from each artifact's ABI and bytecode, and decodes receipts and the router's error. The client reads every pool field, two token balances and an allowance at the slots in `storageLayout`. It finds the source lines that refused a minimum of 907 and a second seed. It also compares raw logs and outputs with expected bytes built without the artifact.
- **Rollback.** The pool is left with less Y than its reserve says, so a payout fails inside the real token after another transfer succeeded. This covers a swap in each direction and a burn, whose first payout succeeds. No storage word of X, Y or P that the checks read may change. For the swap of X for Y and the burn, the client also checks that no log remains. The client's call trace shows that the first transfer succeeded. The failure also runs inside a transaction that succeeds. Once the Y is back, the same call goes through. Reverts by an outer caller after a complete swap or transfer are checked in the same way.
### The route group

Alice pays 100 X. The router takes them, swaps them for 906 Y and deposits the Y in the vault for Bob. The vault earns 94 Y, Bob redeems 500 of his 906 shares for 551 Y and swaps those back for 62 X. A second route then buys 845 Y, which are 764 shares at the new rate. The tests also run a [Solidity client](foundry/src/RoundTrip.sol) that does the whole round trip in one transaction.

- **Failures with a real cause.** An approval of 99 X, a minimum of 907 Y, a pool that cannot pay, and a vault with room for 905 shares. The last one fails after two swaps of tokens have succeeded. The client's call trace shows which calls had succeeded. Later, too many shares, someone else's shares and a minimum of 63 X are refused.
- **Failures of every call.** The round trip makes 16 state-changing calls. In turn, the tests make each one revert with a reason, and make each of the eleven token calls answer `false`. Forge answers in place of the called contract. The reason must arrive, except through the pool, which hides it. Then the same trip succeeds, so nothing of the failures was left.
- **What is compared.** Balances, allowances and named storage words before and after each failure. The client also compares the storage root of every contract, which covers all of its slots, and requires a receipt without logs.

### The token groups

One suite runs on both tokens. It is told the name, symbol, decimals, supply and first holder, which differ between the two, and whether the token has minters, whether its largest allowance is unlimited, and whether it refuses to be sent to itself. Raw return data, logs, refusals and the first three storage slots are checked on top of these.

### The collectible group

The recipients are [Solidity contracts](foundry/src/Receivers.sol). Each logs what its callback was told and what the token says at that moment.

- **Transfers.** Both `safeTransferFrom` overloads, with the exact operator, sender, token and data that the recipient saw. The recipient's logs follow the transfer event, and it already owns the token. An ordinary account is not called.
- **Rights.** A transfer clears the approval of its own token and of no other. An operator is granted, moves a token, is revoked and is then refused.
- **Refusals.** A wrong answer, a revert with a reason and a contract without the callback. The owner and the approval stay, no log remains, and the same approval then works.
- **Interfaces.** Every function of EIP-721, and `supportsInterface` for ERC-165, ERC-721 and `0xffffffff`.

### The assets group

A holds 10, 20 and 30 of the assets 1, 2 and 3. The recipients work as in the collectible group.

- **Transfers.** Moving 4, 20 and 5 in a batch leaves 6, 0 and 25. The recipient is asked once, with the assets and amounts in order, when it holds all of them. An empty batch moves nothing, but it is logged and its recipient is asked. Single transfers, ordinary accounts and operators are checked too.
- **Failures.** 21 of asset 2 in the middle of a batch gives `InsufficientBalance(2, 20, 21)`. Asset 1 twice for 6 gives `InsufficientBalance(1, 4, 6)`. A recipient that gives a batch the answer for a single transfer is refused. ethers decodes the errors from the ABI.
- **Views.** Every function of EIP-1155. `balanceOfBatch` answers in the order asked and refuses lists of different lengths. `supportsInterface` is checked for ERC-165, ERC-1155 and `0xffffffff`.

### Every group

- **Comparison.** Every client run's raw observations must equal those of its group's all-Solidity default run: outputs, statuses, logs, storage words, the storage root of every contract, token balances, wei and the traced calls. Equal roots mean that both languages hold the same words in the same slots. Test sources and test bytecode must have the same digest after every run.
- **Controls.** All 40 run in both profiles, on all-Solidity and on all-Barchan contracts.
  - 19 change one field in a copy of one artifact, and exactly the expected checks must fail. Seven of them are for programs: two for the vault, two for the collectible and three for the multi-asset contract.
  - Two use a wrong pool: one charges no fee and pays 909, and the other ignores a failed token call.
  - Eight are tokens that ignore one part of their configuration: the decimals, the symbol, the name, the supply, the first holder, who may mint, the unlimited allowance or the refusal of itself. Each is one edit of the library or the example, or of the Solidity reference.
  - Five are a router that carries on when the vault fails or the token answers `false`, and a vault that gives shares without being paid, ignores its cap or rounds for the caller.
  - Three are a collectible that keeps an approval after a transfer, keeps a revoked operator or takes any answer for acceptance.
  - Three are a multi-asset contract that checks a batch against the opening balances, takes the answer for a single transfer for a batch, or gives `balanceOfBatch` in the wrong order.

The script lists the tests and checks by name, so a deleted one fails the run.

## Addresses

A fresh node and a fixed deployment order give each role the same address in every run, so observations are compared without translating addresses. `addresses` in each `client.json` lists them.

## Differences between the artifacts

- Barchan's token names its fields `supply`, `balances` and `allowances`; the Solidity token uses `totalSupply`, `balanceOf` and `allowance`. The client finds the balance mapping by its reported type and records the label.
- Barchan's artifact has no solc `metadata`, so the source text comes from its `sources` field. `declaringSource` in [sourcemap.mjs](client/sourcemap.mjs) reads both shapes.
- `caller` is a keyword in a program, so the router's event names that field `caller_`. A client that reads decoded events by name must use `caller_`. The log itself is the same.
- Barchan's ABI lists the constructor of the collectible and of the multi-asset contract, which takes no parameters. solc leaves it out, because the Solidity source writes none. ethers treats both alike.
- Barchan's collectible and multi-asset contract name the operator mapping `operators`, and the latter its balances `held`. The Solidity ones use `isApprovedForAll` and `balances`.
- In Solidity the failing instruction maps to the `require`. In Barchan's default profile it maps to the `item swap_settle` declaration, and the statement that called it is one frame out. The client reports both frames. The optimized profile writes the item's arithmetic in place, so the instruction maps to the statement itself. A Barchan `require`, such as the one that refuses a second seed, maps to itself.

## Limits

- The checks cover the calls listed here on one local Anvil version. They are not a proof.
- `barchan foundry-artifact` maps the code of a `.barchan` program to the published Yul rather than the source, so source maps are checked only for the pool.
- Minting in the last two groups is the example's own function. In neither language does it ask a recipient contract, although EIP-1155 wants that.
- The recipients in the last two groups are always Solidity contracts.
- The route group changes the tokens and the pool together, not one by one.
- A mocked refusal shows what the caller does with it. It doesn't show that the real contract would refuse.
- Gas and code size differ and are not compared.
- Neither the pool nor the token declares a custom error, so the exchange group decodes only the Solidity router's own errors. The assets group decodes a Barchan contract's error.
- The source-map decoder is a small one written from the [solc documentation](https://docs.soliditylang.org/en/v0.8.30/internals/source_mappings.html). The Truffle package we looked at is deprecated. The same code reads both languages.
- Forge records the logs of reverted frames too, so only the client checks that a failed call leaves no log.
- `forge` reads only the bytecode fields. ABI, layout and source-map corruption is noticed by the client alone.
- The router and tests are always built without the optimizer. The profile applies to the contracts of each group.

# Trace a failure to its source

`barchan debug` reads a failing execution and names the expression that failed, with the call that led to it at each level. It works on builds of `.barchan` programs and `CONTRACT` crates, in both solc profiles.

```bash
cd examples/foundry-nested-debug
barchan build vault && barchan build router
VAULT_ARTIFACT=$PWD/vault/out/vault ROUTER_ARTIFACT=$PWD/router/out/router \
  forge test --offline --use "$BARCHAN_SOLC" --match-test test_throughBarchan --debug --dump trace.json
barchan debug --forge-dump trace.json --artifact vault/out/vault --artifact router/out/router
```

```text
NestedDebugTest failed
  cause: checked subtraction leaves its type's range (arithmetic)
  values: left = 7, right = 8
  reverted with: Panic(0x11)
  call stack, outermost first:
   0. NestedDebugTest calls
       at  test/NestedDebug.t.sol:47:9
   1. router.collect [Barchan, default] calls
       at  router/contract.barchan:12:20
       12 |         let paid = vault.withdraw(amount, fee);
          |                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^
   2. vault.withdraw [Barchan, default] calls inside the contract
       at  vault/contract.barchan:9:20
   3. vault.withdraw [Barchan, default] fails
       at  vault/fees.barchan:6:16
       6 |         return amount - fee;
         |                ^^^^^^^^^^^^
```

That is [`examples/foundry-nested-debug`](../examples/foundry-nested-debug/README.md), with the output shortened. Its test deploys the `creation.hex` of each build, which it finds by the two variables. `--debug` needs a `--match-test` that fits one test, and with `--dump` Forge exits with `0` even though that test failed.

### From `barchan client-test`

`client-test` deploys the build to a node of its own, which is gone when it ends. To trace a test that failed there, deploy to a node that stays and run the test on it. Start one in a second terminal:

```bash
anvil --hardfork cancun --steps-tracing
```

Then, in the project, with its own name for `kiosk` and the failing test for `test_oversell`:

```bash
rpc=http://127.0.0.1:8545
export BARCHAN_ADDRESS=$(cast send --rpc-url $rpc --unlocked --from 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266 \
  --json --create "$(cat out/kiosk/creation.hex)" | jq -r .contractAddress)
forge test --use "$BARCHAN_SOLC" --fork-url $rpc --match-test test_oversell --debug --dump trace.json
barchan debug --forge-dump trace.json --artifact out/kiosk
```

If the constructor takes arguments, append them to the code, as in `"$(cat out/kiosk/creation.hex)$(cast abi-encode 'f(uint256)' 10 | cut -c3-)"`.

### From a transaction

For a mined transaction, pass its hash in place of the dump:

```bash
barchan debug --tx "$hash" --rpc-url http://127.0.0.1:8545 --artifact out/kiosk
```

The node must serve `debug_traceTransaction` with every step, which Anvil does only if it was started with `--steps-tracing`. `cast send` refuses a transaction that would fail. Give it a `--gas-limit`, such as `300000`, and it sends the transaction anyway.

## What to pass

- `--artifact DIR`: the published directory of each contract that may be in the trace. Repeat it. The contracts that a program creates come with it.
- `--source DIR`: the project that a build came from, if the build is not inside it. Without one, a program still shows its own text, which the build holds. A `CONTRACT` crate needs it, because its build records only a digest.

## How a frame gets its build

By its code, never by a name. For a transaction, the node gives each account's whole code as it was at that block. A Forge dump does not, so every instruction that ran must be the build's. The report says which of the two it was. A `DELEGATECALL` is matched by the code that ran and not by the account it ran for, and a creation by its creation code, even if it holds another contract's. A contract that the failed transaction itself created is known by that creation. A frame that no build matches is reported as unknown, or as Solidity if Forge names it. If two builds that differ match what ran, neither is chosen, and the report asks for the one that was deployed.

`barchan debug` compiles each build's Yul again with location comments, and requires exactly the published bytes. So a build publishes no map, and none can be out of date.

It refuses the following with `stale_source_map` (exit 11):

- a project's file differs from the one that the build recorded, or is missing
- a contract in the trace runs code that is not the given build's. The message gives the first difference.

A Forge dump shows only the instructions that ran, and those of one account may be in the build while those of another are not. So a build that fits one account does not vouch for the next. If a frame that failed starts as the build does and then differs, it is refused.

## How exact a place is

| `precision` | The place is |
| --- | --- |
| `expression`, `statement` | what failed, or the call that led to it |
| `declaration` | the function or `item` it is in. A build by `translate` records no Rattle source, so nothing closer is known |
| `generated` | code that the compiler wrote: dispatch, or a check of the calldata. A place, if there is one, is the declaration that needed it |
| `shared` | a helper that several places use, when nothing shows which one asked |
| `yul` | a line of the published Yul, for a build that names no source |
| `solidity` | Forge's own location |

Compiled code alone does not say this. solc's optimizer merges equal code of different functions, and its map then names one of them. In either profile solc can drop a check whose result changes nothing. So `barchan debug` runs the frame's generated Yul again, in which nothing is merged, with the call data, storage and replies that the trace holds. That run must make the same calls and writes and end with the same revert data. The statement at which it ends is the place, and the calls inside the contract that led there are the entries above it. For a revert that works in both profiles, but the optimized code may read less, and so tell less.

Two things make deployed code differ from what you wrote or built:

- **Immutables.** The creation code writes their values into the runtime. `barchan debug` compares everything but those words with the build, and reads the values from the deployed code or from the trace.
- **Rattle functions that a `CONTRACT` calls.** The optimized profile writes such a call as word arithmetic with one check ([RFC 0032](rfcs/0032-gas.md)). The second run uses the generated Yul with every call in full, which reverts on the same inputs, so the place is still the expression in the `.rt` file.

Where the trace does not decide, the entry has no `place`. It is `ambiguous`, and `candidates` lists every place that agrees with the trace. That happens in these cases:

- solc dropped the read that a check needed. After `require(x);`, a bare `revert();` ends the call in the same way, so solc drops the check.
- `gasleft()` decided. Its result is not used, so either way may have run.
- Two operands of one expression both fail with the same data, as in `(a / b) - (1 / b)`. The language takes the left one first, and the generated code may take the other.

If too much is unknown, there is no place at all and a `note` says so. The same holds if the second run meets a limit of its own: 256 ways through unknown branches, 16 MiB of memory, 1024 nested calls inside the contract, or a number of statements in proportion to the trace. A way that meets one is never taken for ruled out.

A call that runs out of gas has no such end. In the default profile the place is that of the instruction that ran out. In the optimized profile it is exact if that instruction's operands tell, as those of a storage write do. Otherwise `candidates` lists everything that may have run since the last call or write that the trace shows. In a loop that no gas would end, the second run stops at its limit. Then nothing is exact, and the `note` says that the list may lack a place. It lacks one only if solc left out most of what the generated code does.

A creation can return its code and still fail, because gas is too short to store it or the EVM forbids such code. No statement failed then, and the cause is `code_not_stored`.

A failure is a callee's only if the caller passed it on: the revert data is a copy of the reply, or the source forwards the reply. A caller that catches an error and then reverts with an equal one of its own has failed by itself, and the callee's failure is under `caught`.

## What Foundry changes

Some cheatcodes make Foundry give a caller something other than what its call gave:

- After `vm.expectRevert`, in each of its forms, a revert becomes a success. Such a call did not fail the test. It is listed, with the failure of any callee that it only passed on, under "the test expected this failure", and a later failure is the reported one.
- If the expected revert does not come, or comes with another error, Foundry fails the call with an error of its own. It also does that for a call to an address without code. The entry of the caller then has a `note` with Foundry's text, and the callee's own failure follows if it had one.
- `vm.deployCode` runs a constructor that no instruction of the test's started. The dump shows it as a creation, under the call of the cheatcode.
- `vm.mockCall` and `vm.mockCallRevert` run no code, so the dump has no frame for the call.

`vm.prank` changes no result. Foundry can also fail a test after everything returned, as for a `vm.expectCall` that was not met. The dump does not show that, so a warning says that nothing in it failed.

Some limits:

- `values` holds the two operands only for comparisons, subtractions and some indexes.
- Running out of gas may have its cause elsewhere.
- If a caller of unknown origin ends without data after a callee that also gave none, its failure is only assumed to be the callee's. The entry says so in its `note` and has `assumed` set. A Solidity contract that does so at the expression of the call counts as passing the failure on.
- A Forge dump does not say how deep a call is. The stack, the memory and the result of a call tell which frame goes on after it. If two calls of one function still fit, the dump is refused, and `--tx` can trace the same call.
- Forge's name for a Solidity contract is not compared with its code.
- A transaction is traced in full, for which the node has ten minutes. The trace repeats the frame's memory at every step, so the cost depends on both, and most of it is the node's. In single measurements, one transaction of 16 million gas with little memory took 41 seconds and 1.6 GB. One of 0.8 million gas with 1 KB of memory took 3.4 GB in Anvil and 72 MB in `barchan debug`. One of 1.6 million gas with 60 KB took more than 25 GB in Anvil.
- The node must still have the code of each account at the transaction's block.

## The report

`--format json` gives it as `result`. Each standalone project whose build was passed also gets it as `.barchan/trace.json`, for an editor to open.

| Field of `barchan.debug-trace/1` | Holds |
| --- | --- |
| `trace` | The dump file or the transaction hash |
| `artifacts` | Each build: `dir`, `name`, `profile`, `proof_status`, `runtime_sha256`, the `project` it was compared with, and its `sources` with their digests |
| `frames` | Each frame: `parent`, `kind`, `code_address`, `contract`, `function`, `artifact` (an index), `identified_by` (`whole_code`, `executed_instructions`, `foundry` or `none`), `outcome` (`returned`, `reverted`, `halted` or `code_not_stored`) and `replaced` (`expected_revert` or `forge_error`, if Foundry gave the caller something else) |
| `failure` | `frame`, `cause`, `summary`, `stack`, `values` and `revert_data` (`hex`, `decoded`), or `null` if the outermost call returned |
| `caught` | More of the same, one for each failure that did not end the calls above it. `handled` is `caught` or `expected_revert`, and `null` in `failure` |
| `warnings` | Builds that did not run, and what a build cannot say |

An entry of `stack` has a `frame`, a `kind` (`call`, `internal_call` or `failure`), a `place`, `candidates`, a `note` and `assumed`. A place has `path`, `start`, `length`, `line`, `column`, `end_line`, `end_column`, `excerpt`, `precision`, `function` and `note`. Its `path` starts at the build's project, or at Foundry's.

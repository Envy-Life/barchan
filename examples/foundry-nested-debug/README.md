# A failure two contracts deep

`router` and `vault` are Barchan programs. `Router.collect` works out a fee and calls `Vault.withdraw`, which subtracts it in `Fees.net`, a helper imported from `vault/fees.barchan`. The tests in `test/NestedDebug.t.sol` ask for a fee above the amount, so **they fail on purpose**:

| Test | Path to the failure |
| --- | --- |
| `test_throughBarchan` | test → `Router` → `Vault` → `Fees.net` |
| `test_throughSolidity` | test → `Desk`, a Solidity contract → `Vault` → `Fees.net` |
| `test_caught` | the test catches the vault's revert, then fails its own `require` |

```bash
cd examples/foundry-nested-debug
barchan build vault && barchan build router
VAULT_ARTIFACT=$PWD/vault/out/vault ROUTER_ARTIFACT=$PWD/router/out/router \
  forge test --offline --use "$BARCHAN_SOLC" --match-test test_throughBarchan --debug --dump trace.json
barchan debug --forge-dump trace.json --artifact vault/out/vault --artifact router/out/router
```

`trace.json` is not committed. Add `--profile optimized` to both builds for the other profile. [Trace a failure to its source](../../docs/debugging.md) explains the output, and `tests/debug.rs` runs this example in both profiles.

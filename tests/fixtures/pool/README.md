# Pool fixtures (RFC 0018)

None of these files is compiler output: each is an independent expectation for the pool or a fixture to test it with.

| File | Provenance |
|---|---|
| `ReferencePool.sol` | A **hand-written** Solidity pool with exactly RFC 0018 D3's rules and storage roots. It inherits from no library, and every failure reverts with empty data. |
| `TokenDouble.sol` | A **hand-written** RFC 0007 token that misbehaves on a chosen `transfer` or `transferFrom` call, by the table in `src/oracle/double.rs`. |
| `double.ORACLE` | The double's model at `TokenDouble.sol`'s roots. |

`test-deployments` runs a multi-contract `SCENARIOS` file on them with the pinned solc 0.8.30, through `--solidity-set`. If the model and the reference pool disagree, find which one departs from D3 before editing either.

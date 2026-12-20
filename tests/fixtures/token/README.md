# Token fixtures (RFC 0007)

None of these files is compiler output. Each one is an independent expectation for the token.

| File | Provenance |
|---|---|
| `abi.json` | Selectors and event topics computed with `cast sig` and `cast keccak` from Foundry 1.5.1. `tests/token.rs` checks them against the crate's Keccak and, with `RATTLE_EVM_SOLC` set, against `solc --hashes` on the reference token. |
| `ReferenceToken.sol` | A **hand-written** Solidity token with exactly the RFC 0007 policy, for differential runs on Anvil. It inherits from no library. Every failure reverts with empty data. Build it with the pinned solc 0.8.30. |
| `sequences.json` | **Hand-derived** call sequences: the RFC's issuance sequence, the Wave 2 shared case, policy-independent edges, and the owner-as-spender, maximum-allowance and full-word cases. After deployment and after each step, `balances` and `allowances` list every nonzero entry, so an omitted entry is zero. A step either lists its one log or sets `"revert": true`. |

`tests/token.rs` runs the independent model in `src/oracle/token.rs` on every sequence and compares the event or failure and the full state after each step. A sequence is a hand-written expectation: if the model disagrees, find which one is wrong before editing either.

# RFC 0008 · Prove stateful execution and the token invariants

**Status** Proposed · **Milestone** Wave 2 D · **Date** 2026-12-20

**One PR** extending [RFC 0005](0005-runtime-proof.md) through storage, caller identity and token behavior. This absorbs proposed RFC 0014 and includes the final [Wave 2 review](wave-2.md). Own `verification/` and the evidence summary. Begin with Wave 1 fixtures while A–C run. Bind the token theorem only to the final artifacts from [C](0007-erc20.md).

## Decision

Extend the existing [Lean model and checker](../../verification/README.md) in stages inside one PR. First establish state and caller semantics on small, already deployed examples. Then prove the exact primary token's deployment and runtime preserve an independent abstract ledger. This bounds the claim to specific artifacts and assumptions. A source proof or a passing trace cannot substitute for a missing bytecode theorem.

## Proposed usage

Build proved artifacts in a fresh directory using the pinned compiler. The extended checker accepts the additional supported schemas and a deployment record for the primary token. The token record below is supplied by C. Keep reports outside the artifact directories.

```sh
verification/check.sh "$scratch/stored_counter" --clean
verification/check.sh "$scratch/caller_a"
verification/check.sh "$scratch/token" --deployment "$scratch/token-deployment.json"
```

| Fixture | Required result | Negative control |
| --- | --- | --- |
| `stored_counter` | A successful step updates only slot 0. A step at 255 reverts with identical storage. | Mutate the write slot |
| `caller_a` | Only the configured immediate caller can run the step | Change the high address bytes or substitute transaction origin |
| `token` | Constructor establishes the supply invariant. Every supported call refines the ledger transition. | Exchange allowance keys or omit a debit |
| `token_alt` | Anvil agrees with C's model. The primary theorem cannot attest a different layout. | Reuse the primary proof report |

## Obligations

1. Extend the machine with caller, persisted storage, logs, snapshot and rollback, creation and the additional instructions actually reached. Distinguish invalid execution, unsupported instructions and insufficient proof fuel from ordinary reverts. Retain the existing pure theorems.
2. Define an independent ledger specification and an explicit relation between concrete storage and abstract balances and allowances. State assumptions on available gas, the EVM model and distinct derived storage positions for the accessed keys. Do not assume an injective hash over all keys. List any additional trusted primitives and the scope of their use.
3. Prove the checked creation bytes and recorded arguments initialize supply, balances and the issuance log and install the exact runtime. Prove a single-call preservation theorem over related reachable states, caller, value and calldata. Cover exact return or revert bytes, event order, allowance changes, self-transfers and preservation of untouched keys. Induct over finite call sequences to derive supply conservation. Express totals as mathematical integers.
4. Extend the artifact binding checks for the exact supported manifest, MIR, layout, constructor arguments, ABI and byte arrays. Refuse mismatched or unsupported inputs even with freshly recomputed file digests. Keep the Rattle source proof status unchanged. A failed check returns nonzero with the failed obligation and no new success report.

## Acceptance and integration

- [ ] Rebuild from clean Lean state, audit every theorem's dependencies under the existing policy and reject proof placeholders or new unchecked assumptions. Keep the Lean specification independent of the compiler and token oracle.
- [ ] Compare concrete traces with Anvil, including failed transactions and logs. Run all negative controls. Record the revision, model, tool versions, exact artifacts, theorem names, assumptions and any missing obligations. Partial results stay explicitly partial.
- [ ] Recheck final C outputs after rebasing. Rerun the [Wave 2 handoff checks](wave-2.md#compatibility-and-handoff), inspect shared registrations and retire temporary wiring. Include the combined results in this PR. Avoid unrelated cleanup.
- [ ] Limit the verification claim to the proved programs under the stated model. No claim of general compiler correctness, full gas semantics, production readiness or proof of the alternate token follows.

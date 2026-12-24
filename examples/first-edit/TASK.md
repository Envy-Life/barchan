# Task: make the increment add more

You have a `uint8` contract with one function, `increment(uint8 x)`. It returns `x + 1` and reverts when that does not fit in a `uint8`. `K` is given to you: a whole number from 2 to 200.

1. Create the project and get its client tests to pass.
2. Change the code so that `increment` returns `x + K`, and change its bound so that it accepts exactly the inputs whose result fits, `x < 256 - K`. Change nothing else.
3. Run the tools. What the project promises about `increment` still says `x + 1`, so they must fail. Find the disagreement from their report.
4. Correct every place that still promises `x + 1`.
5. Get the client tests to pass on the changed contract.
6. Deploy the contract to a local Anvil node. `increment(255 - K)` must return 255 and `increment(256 - K)` must revert.

## Rules

- The client tests are `Assertions.sol`, the same file on both sides. Its one permitted edit is `ADDED`, from `1` to `K`.
- A result counts only if it belongs to the sources as they are now.
- Both sides use solc 0.8.30 for Cancun, and the same Foundry.

## The two sides

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
| Start | `barchan init`, with `barchan/Increment.t.sol` and `Assertions.sol` as its client tests | the files in `solidity/`, with `Assertions.sol` in `test/` |
| Code and bound (step 2) | the body and `requires` in `src/lib.rt` | the `return` and `require` in `src/Increment.sol` |
| Promises (step 4) | `ensures`, `ORACLE` and `ADDED` | the `@return` comment and `ADDED` |
| Check | `barchan build`, then `barchan client-test` | `forge test` |

A passing check does not mean the same on both sides. `barchan build` proves the promise for every input, and `forge test` runs the assertions, which here try all 256 inputs.

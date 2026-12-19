# Caller fixtures (RFC 0003)

## Forwarder F

`src/evmtest/caller.rs` builds F from three constants. F is **hand-written EVM bytecode**, assembled by hand from the listing below. It is independent of rattle-evm's Yul generator and solc. It shows that the contract sees the immediate caller, not the transaction origin.

The target address T is spliced into the `PUSH20` immediate when the test deploys F. F has no constructor arguments and does not change the calldata. The test checks three things:
- the installed code equals the spliced runtime;
- `callerAddress()` through F returns F, which shows the inner call ran;
- F differs from A and B.

Creation code is `602e600a5f39602e5ff3` followed by the 46-byte (0x2e) runtime. It `CODECOPY`s the bytes at offset 10 to memory 0 and returns them.

Runtime: `365f5f375f5f365f5f73` + T (40 hex digits) + `5af13d5f5f3e602a573d5ffd5b3d5ff3`

| Offset | Bytes | Instruction | Effect |
|---|---|---|---|
| 00 | `36 5f 5f 37` | CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY | Copy all calldata to memory 0 |
| 04 | `5f 5f 36 5f 5f` | PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH0 | retSize 0, retOffset 0, argsSize, argsOffset 0, value 0 |
| 09 | `73` T | PUSH20 T | Target address (bytes 0a–1d) |
| 1e | `5a f1` | GAS CALL | Call T with all gas and no value |
| 20 | `3d 5f 5f 3e` | RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY | Copy the return data to memory 0 |
| 24 | `60 2a 57` | PUSH1 0x2a JUMPI | Jump to 2a on success |
| 27 | `3d 5f fd` | RETURNDATASIZE PUSH0 REVERT | Revert with the callee's data |
| 2a | `5b 3d 5f f3` | JUMPDEST RETURNDATASIZE PUSH0 RETURN | Return the callee's data |

`PUSH0` requires Shanghai or later, and the node runs Cancun. `tests/caller.rs` checks the instruction sequence, the `JUMPDEST` offset and the spliced address without any tools.

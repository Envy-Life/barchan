// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint128 low;
    uint128 public high;

    function set() external returns (uint256 slot, uint256 offset) {
        assembly {
            slot := high.slot
            offset := high.offset
            sstore(slot, or(shl(mul(offset, 8), 9), 5))
        }
    }
}

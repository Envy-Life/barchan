// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Pair {
    uint128 a;
    uint128 b;

    function set() external {
        a = 1;
        b = 2;
    }

    function first() external view returns (uint256) {
        return a;
    }
}

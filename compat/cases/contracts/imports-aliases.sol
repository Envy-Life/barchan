// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {plus as add, OFFSET as SHIFT} from "./imports-aliases.sol";

uint256 constant OFFSET = 40;

function plus(uint256 a, uint256 b) pure returns (uint256) {
    return a + b;
}

contract C {
    function f(uint256 x) external pure returns (uint256) {
        return add(x, SHIFT);
    }

    function twice(uint256 x) external pure returns (uint256) {
        return add(x, x);
    }
}

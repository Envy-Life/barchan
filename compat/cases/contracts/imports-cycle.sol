// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import "./imports-cycle.sol" as Self;

function isEven(uint256 n) pure returns (bool) {
    return n == 0 ? true : Self.isOdd(n - 1);
}

function isOdd(uint256 n) pure returns (bool) {
    return n == 0 ? false : Self.isEven(n - 1);
}

contract C {
    function f(uint256 n) external pure returns (bool) {
        return Self.isEven(n);
    }
}

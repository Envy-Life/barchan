// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 key, uint256 amount) public pure returns (uint256) {
        return 10 * key + amount;
    }

    function g() external pure returns (uint256) {
        return f({amount: 2, key: 3});
    }
}

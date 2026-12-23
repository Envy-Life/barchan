// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 a;
    uint256 b;

    function f() external view returns (uint256) {
        uint256 x = a;
        uint256 x = b;
        return x;
    }
}

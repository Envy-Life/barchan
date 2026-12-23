// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint256) {
        uint256[3] memory x = [uint256(10), 20, 30];
        return x[3];
    }
}

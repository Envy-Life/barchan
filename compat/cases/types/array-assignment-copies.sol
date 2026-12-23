// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint256, uint256) {
        uint256[2] memory a = [uint256(1), 2];
        uint256[2] memory b = a;
        b[0] = 9;
        return (a[0], b[0]);
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function fixedAt(uint256 i) external pure returns (uint256) {
        uint256[3] memory x = [uint256(10), 20, 30];
        return x[i];
    }

    function nested(uint256 length) external pure returns (uint256, uint256) {
        uint256[][5] memory x;
        x[2] = new uint256[](length);
        x[2][6] = 42;
        return (x[2][6], x.length);
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function pairs() external pure returns (uint24[2][4] memory) {
        return [[uint24(0x1), 1], [0xffffff, 2], [uint24(0xff), 3], [uint24(0xffff), 4]];
    }

    function sum() external pure returns (uint256, uint256) {
        uint256[3] memory x = [uint256(1), 2, 3];
        return (x.length, x[0] + x[1] + x[2]);
    }
}

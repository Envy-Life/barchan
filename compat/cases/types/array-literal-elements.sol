// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function pair(uint256 i) external pure returns (uint24, uint24) {
        uint24[2][4] memory x = [[uint24(0x1), 1], [0xffffff, 2], [uint24(0xff), 3], [uint24(0xffff), 4]];
        return (x[i][0], x[i][1]);
    }

    function sum() external pure returns (uint256, uint256) {
        uint256[3] memory x = [uint256(1), 2, 3];
        return (x.length, x[0] + x[1] + x[2]);
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function fixedAt(uint256 i) external pure returns (uint256) {
        uint256[3] memory x = [uint256(10), 20, 30];
        return x[i];
    }

    function grid(uint256 row, uint256 column, uint256 value) external pure returns (uint256, uint256, uint256, uint256) {
        uint256[3][2] memory cells;
        cells[row][column] = value;
        uint256 weight = 0;
        for (uint256 i = 0; i < 2; i++) {
            for (uint256 j = 0; j < 3; j++) {
                weight += cells[i][j] * (10 * i + j);
            }
        }
        return (cells[row][column], weight, cells.length, cells[0].length);
    }
}

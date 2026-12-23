// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    struct Row { string name; uint256[] values; }

    function sum(uint256[] memory list) external pure returns (uint256 total) {
        for (uint256 i = 0; i < list.length; i++) total += list[i];
    }

    function count(Row[] memory rows) external pure returns (uint256, uint256) {
        return (rows.length, rows[0].values.length);
    }
}

// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Nested {
    struct Row {
        bytes raw;
        uint16[] marks;
        bytes3 tag;
    }

    event Lists(string[] indexed names, uint16[][] indexed grid, bytes3[2] indexed tags);
    event Rows(Row indexed row, string indexed name, string plain);

    function lists(string[] calldata names, uint16[][] calldata grid, bytes3[2] calldata tags) external {
        emit Lists(names, grid, tags);
    }

    function rows(Row calldata row, string calldata name) external {
        emit Rows(row, name, name);
    }
}

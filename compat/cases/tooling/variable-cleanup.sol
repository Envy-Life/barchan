// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Cleaner {
    event Seen(uint8 value);

    mapping(uint8 => uint256) public marks;

    function next(uint8 x, int8 y) external pure returns (bool, uint8, bool, int8) {
        unchecked {
            uint8 a = x + 1;
            int8 b = y + 1;
            return (a == 0, a, b < 0, b);
        }
    }

    function mark(uint8 x, uint256 value) external {
        unchecked {
            marks[x + 1] = value;
            emit Seen(x + 1);
        }
    }
}

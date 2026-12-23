// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

abstract contract Base {
    uint256 internal first;
    mapping(address => mapping(uint256 => int256)) internal book;
}

contract C is Base {
    bytes32 internal last;
    mapping(bytes32 => bool) internal flags;
    mapping(int8 => uint16) internal score;
    function write(uint256 k, int256 v, bytes32 tag) external {
        first += k;
        book[msg.sender][k] -= v;
        last = tag;
        flags[tag] = !flags[tag];
        score[-1] = uint16(k);
        score[int8(uint8(k))] += 1;
    }
    function read(address who, uint256 k) external view returns (int256) { return book[who][k]; }
    function scored(int8 k) external view returns (uint16) { return score[k]; }
}

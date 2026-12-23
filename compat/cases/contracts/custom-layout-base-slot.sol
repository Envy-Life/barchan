// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C layout at 0xAAAA + 0x11 {
    uint256 a;
    uint256 b;
    mapping(address => uint256) m;

    function fill() external {
        a = 1;
        b = 2;
        m[msg.sender] = 3;
    }
}

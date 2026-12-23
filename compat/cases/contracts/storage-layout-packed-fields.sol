// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint128 low;
    uint64 mid;
    bool flag;
    address who;

    function fill() external {
        low = 5;
        mid = 6;
        flag = true;
        who = msg.sender;
    }

    function update() external {
        mid = type(uint64).max;
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 a;
    address b;
    uint256 c;
    bool d;

    function fill(address who) external {
        a = 1;
        b = who;
        c = 2;
        d = true;
    }
}

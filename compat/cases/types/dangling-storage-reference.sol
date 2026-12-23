// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256[][] s;

    constructor() {
        s.push();
    }

    function f() external returns (uint256, uint256) {
        uint256[] storage ptr = s[s.length - 1];
        s.pop();
        ptr.push(0x42);
        s.push();
        return (s[s.length - 1].length, s[s.length - 1][0]);
    }
}

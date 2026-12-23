// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256[] wide;
    uint128[] narrow;
    uint24[][] nested;

    function fill() external {
        wide.push(11);
        wide.push(12);
        narrow.push(1);
        narrow.push(2);
        narrow.push(3);
        nested.push();
        nested.push() = new uint24[](7);
        nested[1][6] = 0xabcdef;
    }

    function drop() external {
        wide.pop();
    }
}

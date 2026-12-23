// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Choice { Left, Right, Straight, Still }

    function f() external pure returns (Choice) {
        Choice c = 1;
        return c;
    }
}

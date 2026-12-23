// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Choice { Left, Right, Straight, Still }

    function from(int256 x) external pure returns (Choice) {
        return Choice(x);
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Choice { Left, Right, Straight, Still }

    Choice choice;

    function from(uint256 x) external pure returns (Choice) {
        return Choice(x);
    }

    function set(Choice x) external returns (uint256) {
        choice = x;
        return uint256(choice);
    }

    function get() external view returns (Choice, bool, bool) {
        return (choice, choice == Choice.Left, choice < Choice.Straight);
    }
}

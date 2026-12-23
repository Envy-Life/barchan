// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 calls;

    function touch() internal returns (bool) {
        calls += 1;
        return true;
    }

    function skip() external returns (bool, bool) {
        return (false && touch(), true || touch());
    }

    function run() external returns (bool a, bool b) {
        a = true && touch();
        b = false || touch();
    }
}

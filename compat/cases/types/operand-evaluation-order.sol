// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    int256 counter;

    function next() internal returns (int256) {
        counter += 1;
        return counter;
    }

    function f() external returns (int256) {
        return next() - next();
    }
}

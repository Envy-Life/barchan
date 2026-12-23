// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    int256 counter;

    function next() internal returns (int256) {
        counter += 1;
        return counter;
    }

    function digits() external returns (int256) {
        int256 a = next();
        int256 b = next();
        int256 c = next();
        return a * 100 + b * 10 + c;
    }

    function difference() external returns (int256) {
        int256 a = next();
        int256 b = next();
        return a - b;
    }
}

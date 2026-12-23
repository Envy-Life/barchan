// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

type Fixed is uint256;

function add(Fixed a, Fixed b) pure returns (Fixed) {
    return Fixed.wrap(Fixed.unwrap(a) + Fixed.unwrap(b));
}

function eq(Fixed a, Fixed b) pure returns (bool) {
    return Fixed.unwrap(a) == Fixed.unwrap(b);
}

using {add as +, eq as ==} for Fixed global;

contract C {
    function sum(Fixed a, Fixed b) external pure returns (Fixed) {
        return a + b;
    }

    function same(Fixed a, Fixed b) external pure returns (bool) {
        return a == b;
    }
}

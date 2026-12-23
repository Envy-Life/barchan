// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

type Fixed is uint256;

function add(Fixed a, Fixed b) pure returns (Fixed) {
    return Fixed.wrap(Fixed.unwrap(a) + Fixed.unwrap(b));
}

using {add as +} for Fixed;

contract C {}

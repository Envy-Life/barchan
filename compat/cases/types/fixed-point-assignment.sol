// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure {
        ufixed128x18 price = 1.5;
        price;
    }
}

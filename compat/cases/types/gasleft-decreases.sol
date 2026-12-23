// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 x;

    function f() external returns (bool) {
        uint256 start = gasleft();
        x = start;
        return start - gasleft() >= 100;
    }
}

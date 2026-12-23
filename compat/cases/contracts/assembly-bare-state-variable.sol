// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 x;

    function f() external view returns (uint256 r) {
        assembly {
            r := x
        }
    }
}

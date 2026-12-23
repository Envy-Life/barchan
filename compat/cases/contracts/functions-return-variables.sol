// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(bool early) external pure returns (uint256 x, bool done) {
        if (early) {
            return (7, true);
        }
        x = 3;
    }
}

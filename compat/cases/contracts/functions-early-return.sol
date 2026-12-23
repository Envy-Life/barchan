// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 calls;

    function f(bool early) external returns (uint256, bool) {
        if (early) {
            return (7, true);
        }
        calls += 1;
        return (3, false);
    }
}

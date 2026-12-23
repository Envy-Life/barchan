// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 stored;

    function swap(uint256 next) external returns (uint256) {
        uint256 old = stored;
        stored = next;
        return old;
    }
}

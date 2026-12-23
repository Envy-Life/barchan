// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function choose(bool first, uint256 a, uint256 b) external pure returns (uint256) {
        return first ? a : 1 / b;
    }

    function small(bool one) external pure returns (uint256) {
        return 255 + (one ? 1 : 0);
    }
}

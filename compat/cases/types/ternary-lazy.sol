// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function choose(bool first, uint256 a, uint256 b) external pure returns (uint256) {
        return first ? a : 1 / b;
    }

    function sign(int256 x) external pure returns (int256) {
        return x > 0 ? int256(1) : x < 0 ? -1 : int256(0);
    }

    function small(bool one) external pure returns (uint256) {
        uint8 sum = 255 + (one ? 1 : 0);
        return sum;
    }
}

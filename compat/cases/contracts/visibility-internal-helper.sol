// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function covers(uint256 x, uint256 a) internal pure returns (bool) {
        return a <= x;
    }

    function check(uint256 x, uint256 a) external pure returns (bool) {
        return covers(x, a);
    }
}

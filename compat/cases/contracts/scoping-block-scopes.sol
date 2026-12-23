// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function disjoint() external pure returns (uint256 total) {
        {
            uint256 same = 1;
            total += same;
        }
        {
            uint256 same = 2;
            total += same;
        }
    }

    function shadow() external pure returns (uint256) {
        uint256 x = 1;
        {
            x = 2;
            uint256 x;
        }
        return x;
    }

    function initial() external pure returns (uint256) {
        uint256 x;
        return x;
    }
}

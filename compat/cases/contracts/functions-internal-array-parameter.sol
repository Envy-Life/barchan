// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 a, uint256 b) external pure returns (uint256) {
        return weigh([a, b]);
    }

    function weigh(uint256[2] values) internal pure returns (uint256) {
        return values[0] * 10 + values[1];
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function add(uint256 x, uint256 y, uint256 k) external pure returns (uint256) {
        return addmod(x, y, k);
    }

    function mul(uint256 x, uint256 y, uint256 k) external pure returns (uint256) {
        return mulmod(x, y, k);
    }
}

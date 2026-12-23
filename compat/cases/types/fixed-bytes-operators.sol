// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function parts(bytes4 x) external pure returns (bytes4, bytes4, bytes4, uint256) {
        return (x << 8, x >> 8, ~x, x.length);
    }

    function at(bytes4 x, uint256 k) external pure returns (bytes1) {
        return x[k];
    }

    function less(bytes2 x, bytes2 y) external pure returns (bool) {
        return x < y;
    }
}

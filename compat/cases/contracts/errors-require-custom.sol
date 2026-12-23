// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

error TooLow(uint256 value);

contract C {
    function check(uint256 v) external pure returns (uint256) {
        require(v > 10, TooLow(v));
        return v;
    }
}

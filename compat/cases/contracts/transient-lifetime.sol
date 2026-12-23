// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 transient temporary;
    uint256 persistent;

    function peek() external view returns (uint256) {
        return temporary;
    }

    function write(uint256 v) external returns (uint256) {
        temporary = v;
        persistent = 1;
        return this.peek();
    }

    function copy() external returns (uint256) {
        persistent = temporary + 5;
        return temporary;
    }
}

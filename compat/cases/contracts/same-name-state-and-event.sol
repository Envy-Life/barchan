// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 moved;

    event moved(uint256 amount);

    function get() external view returns (uint256) {
        return moved;
    }
}

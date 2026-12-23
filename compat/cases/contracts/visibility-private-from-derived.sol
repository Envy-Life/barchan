// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    uint256 private hidden;
}

contract C is Base {
    function read() external view returns (uint256) {
        return hidden;
    }
}

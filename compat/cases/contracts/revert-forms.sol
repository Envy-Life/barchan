// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

error Denied(address who);

contract C {
    function run(uint256 mode) external view returns (uint256) {
        if (mode == 0) {
            revert();
        }
        if (mode == 1) {
            revert("text");
        }
        if (mode == 2) {
            revert Denied(msg.sender);
        }
        return mode;
    }
}

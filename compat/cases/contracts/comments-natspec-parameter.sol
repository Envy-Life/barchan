// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    /// @param y there is no such parameter
    function f(uint256 x) external pure returns (uint256) {
        return x; // an ordinary comment, like /* this one */
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function move(uint256 from, uint256 to, uint256 amount) external pure returns (uint256 fromAfter, uint256 toAfter) {
        require(amount <= from);
        return (from - amount, to + amount);
    }
}

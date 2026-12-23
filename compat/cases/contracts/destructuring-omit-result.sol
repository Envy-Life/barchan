// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function move(uint256 from, uint256 to, uint256 amount) internal pure returns (uint256, uint256) {
        require(amount <= from);
        return (from - amount, to + amount);
    }

    function credited(uint256 from, uint256 to, uint256 amount) external pure returns (uint256) {
        (, uint256 result) = move(from, to, amount);
        return result;
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event Raw(uint256 indexed a, uint256 indexed b, uint256 indexed c, uint256 indexed d, uint256 e) anonymous;

    function fire() external {
        emit Raw(1, 2, 3, 4, 5);
    }
}

// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    event moved(uint256 amount);
}

contract C is Base {
    function moved() external pure returns (uint256) {
        return 1;
    }
}

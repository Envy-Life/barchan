// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    function hidden() private pure returns (uint256) {
        return 1;
    }
}

contract C is Base {
    function read() external pure returns (uint256) {
        return hidden();
    }
}

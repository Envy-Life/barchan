// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

library C {
    event Ran(uint256 v);

    function log(uint256 v) external {
        emit Ran(v);
    }

    function twice(uint256 v) external pure returns (uint256) {
        return 2 * v;
    }
}

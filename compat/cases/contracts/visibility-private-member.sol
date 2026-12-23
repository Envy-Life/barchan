// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function secret() private pure returns (uint256) {
        return 1;
    }
}

contract D {
    function read(C c) external pure returns (uint256) {
        return c.secret();
    }
}

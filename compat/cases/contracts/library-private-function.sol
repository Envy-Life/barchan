// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

library Fees {
    function secret(uint256 x) private pure returns (uint256) {
        return x;
    }
}

contract C {
    function f(uint256 x) external pure returns (uint256) {
        return Fees.secret(x);
    }
}

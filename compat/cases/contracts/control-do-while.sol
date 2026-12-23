// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function atLeastOnce(uint256 n) external pure returns (uint256 runs) {
        do {
            runs++;
        } while (runs < n);
    }
}

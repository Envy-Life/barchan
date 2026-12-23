// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function pick() external pure returns (uint256 sum) {
        for (uint256 i = 1; i <= 10; i++) {
            if (i == 3) {
                continue;
            }
            if (i == 7) {
                break;
            }
            sum += i;
        }
    }

    function fact(uint256 n) external pure returns (uint256 product) {
        product = 1;
        while (n > 0) {
            product *= n;
            n--;
        }
    }
}

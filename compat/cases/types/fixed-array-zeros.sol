// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function put(uint256 i, uint256 v) external pure returns (uint256, uint256, uint256, uint256) {
        uint256[7] memory a;
        a[i] = v;
        uint256 sum = 0;
        for (uint256 j = 0; j < a.length; j++) sum += a[j];
        return (a.length, sum, a[0], a[6]);
    }
}
